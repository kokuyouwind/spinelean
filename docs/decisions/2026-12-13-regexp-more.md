# 正規表現の続き（名前つきの組・`s[re]`・`rindex`・`partition`・`split` の limit・`gsub` のブロックと Hash）（2026-12-13）

docs/decisions/2026-12-13-regexp.md の「入れなかったもの」のうち、String と MatchData のメソッドを足す。ユーザーの方針
（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続きで、範囲は
「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。基準は CRuby 4.0.4（re.c・string.c）。Value・Expr に構成子は足さない。

## 名前つきの組

- `(?<名前>…)`・`(?'名前'…)` を読む。名前は英字か `_` で始まり、英字・数字・`_` が続くもの。同じ名前を2度使うものは読まない
- Onigmo と同じく、名前つきの組があると名前のない `(…)` は組にしない（番号は名前つきの組だけに開いた順につく）
- 組の名前は Regexp の値には持たず、中身を読むたびに求める（`ReProg.names`。`reNamesOf`）
- MatchData の `[]`・`begin`・`end`・`match`・`match_length`・`offset`・`byteoffset` は名前（String・Symbol）も受け取る。
  ない名前は IndexError「undefined group name reference: 名前」（CRuby の `namev_to_backref_number`）
- `names`・`named_captures`（Regexp は `{"名前" => [番号]}`、MatchData は `{"名前" => 組の文字列か nil}`）、`inspect` は番号の代わりに名前
- `$~[:名前]` は `$~` の読み替え（docs/decisions/2026-12-13-regexp.md）のまま読める
- `/(?<x>…)/ =~ s`（Prism の MatchWriteNode）は、ast.rb が `$~ = re.%tilde(s); x = $~ ? $~[:x] : nil; $~ ? $~.begin(0) : nil` に読む
  （CRuby は当たらなければ名前の変数を nil にする）

## 置き換えの文字列

`sub`・`gsub` の置き換えの `\k<名前>` と `\+`（最後に当たった組）を足した（CRuby の `rb_reg_regsub`）。

- 名前つきの組のある正規表現では `\1`〜`\9` は何も出さない（`onig_noname_group_capture_is_active` が偽）。`\0`・`\&` は出す
- `\k<名前>` のない名前は IndexError（名前つきの組のない正規表現でも）、`>` で閉じない `\k<` は RuntimeError、`<` の続かない `\k` はそのまま

## 足す String のメソッド

| 書き方 | 値 | CRuby |
| --- | --- | --- |
| `s[re]`・`s[re, n]`・`s[re, 名前]`・`slice` も（Symbol も） | 当たったところ（組 n。負の n は `m[n]` と同じ）か nil | `rb_str_subpat` |
| `rindex(re)`・`rindex(re, pos)` | pos（既定は長さ。負なら末尾から、長さより後ろなら長さ）から左へ、当たる始まりを探す | `rb_str_rindex_m`（`rb_reg_search` の後ろ向き） |
| `partition(re)`・`rpartition(re)` | `[前, 当たり, 後ろ]`。`rpartition` は末尾から左へ探す。当たらなければ `[s, "", ""]`・`["", "", s]` | `rb_str_partition`・`rb_str_rpartition` |
| `split(re, limit)`・`split(str, limit)` | 下の「`split` の limit」 | `rb_str_split_m` |
| `gsub(pat) { … }`・`sub(pat) { … }`（pat は正規表現） | 当たったところを順にブロックに渡し、ブロックの値の `to_s` で置き換える | `str_gsub`・`rb_str_sub_bang` |
| `gsub(pat, hash)`・`sub(pat, hash)`・`gsub!`・`sub!`（pat は正規表現か String） | 当たった文字列をキーにした Hash の値（なければ既定値）の `to_s` で置き換える。`!` は当たらなければ nil | 同上（`rb_hash_aref`） |
| `split(re) { … }`・`split(x, limit) { … }`・`scan(re) { … }`（組のない正規表現だけ） | 要素を順にブロックに渡して自分を返す | |
| `Symbol#match?(str)` | String は `Regexp.escape` した中身の正規表現 | `sym_match_m_p` |

- 括弧のない `gsub(re, "k" => v)`（Prism の KeywordHashNode）は、`sub`・`gsub`・`sub!`・`gsub!` の最後の引数のときだけ Hash リテラルに読む
- MatchData の `m[i, len]` は `to_a` の部分の配列（CRuby の `match_ary_subseq`）

### `split` の limit

CRuby の `rb_str_split_m` の正規表現の場合をそのまま写した（`reSplitLoop`・`reSplitN`）。

- limit が 1 なら全体（空なら空の配列）。正の limit は区切りの数を `limit - 1` までにして、残りを（空でも）最後に出す
- 負の limit は後ろの空の部分を消さない。0 は limit なしと同じ
- 区切りの組も入る（limit は組を数えない）
- String の区切りは、`Regexp.escape` した正規表現と同じ。ただし `" "`（空白の並びで分ける）は意味論の対象外のまま
- 中身が空の正規表現（`//`）は CRuby では1文字ずつ分ける別の道を通るが、正規表現の道でも同じ結果になる（差分テストで確かめた）

## 入れなかったもの

- 書き換えできる String の `gsub`・`sub`・`scan`・`split` のブロック（docs/decisions/2026-12-13-string-misc.md と同じ理由。
  CRuby はブロックが中身を書き換えたかを中身の置き場所で見るので、意味論では決められない）と、ブロックつきの `gsub!`・`sub!`
- 組のある正規表現の `scan` のブロック（組の配列を渡す）
- `Regexp.last_match`・`Regexp.new`・`Regexp.escape`・`Regexp.union`、`case`/`when` の正規表現、`values_at` の名前
- 同じ名前を2度使う名前つきの組、`(?<=…)` などの先読み・後読み、後方参照 `\k<名前>`（正規表現の中）

## Spinel との差

harness/regexp_check.rb（固定シード 1 の 120 個。手元では CRuby とシード 1〜8、Spinel とシード 1〜5 の 150〜200 個）で、次のほかは
Spinel が CRuby と同じ値を返した（名前つきの組・`rindex`・`partition`・limit つきの `split`・ブロックと Hash リテラルの `gsub` を含む）。
下書きは非公開 Artifact「Spinel バグ報告の下書き」の reports/ に1件ずつ。

- `s[re, n]`・`slice(re, n)` の負の n が nil（CRuby は `MatchData#[]` と同じく末尾から数えた組）。
  reports/2026-12-13-str-subpat-negative-group.md（T48）、回帰は tests/programs/regexp_slice_neg_spinel_bugs.rb。
  ランダムな差分テストは負の n を `--cruby-only` でだけ作る
- `gsub(re, Hash.new(既定値))` が TypeError（Hash リテラルは一致）。
  reports/2026-12-13-gsub-hash-new-default.md（T49）、回帰は tests/programs/gsub_hash_default_spinel_bugs.rb
