# 添字の代入・upto・dump・書記素などの String のメソッド（2026-12-13）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
docs/coverage/features.md の String の未・一部の項目から、意味論の値で決められるものを選んだ。範囲はユーザーの
「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 足すもの

| メソッド | 値 | CRuby 4.0.4 |
| --- | --- | --- |
| 書き換えできる String の `s[i] = t`・`s[i, len] = t`・`s[r] = t`（r は Integer の Range。始まり・終わりのないものも）・`s[u] = t`（u は String） | 中身の一部を t にして、代入した値（t）を返す。len が負・i が範囲の外・u が現れなければ IndexError、Range の始まりが範囲の外なら RangeError | `rb_str_aset`・`rb_str_aset_m`・`rb_str_update_0`・`rb_range_component_beg_len`（err = 2） |
| 書き換えできる String の `upto(e)`・`upto(e, excl)`（ブロックつき） | 呼んだときの中身から始める（書き換えのない String の `upto` と同じ `strUptoO`）。受け手を返す | `rb_str_upto_each` は始まりを複製する |
| `dump` | `inspect` と同じ書き方で、名前のない制御文字を `\xXX` にしたもの | `rb_str_dump` |
| `dedup` | 同じ中身（凍結した String。意味論の `.str` は書き換えられない） | `rb_str_uminus` |
| `encode`（引数なしか `"UTF-8"`）・`scrub`（引数なしか String 1つ） | 同じ中身の新しい String（意味論の文字列はいつも正しい UTF-8 なので、直すところがない） | `str_encode`・`str_scrub`（直すところがなければ `str_duplicate`） |
| `valid_encoding?` | true | |
| `encode!`（引数なしか `"UTF-8"`）・`scrub!`（引数なしか String 1つ） | 書き換えずに受け手を返す | |
| `append_as_bytes(...)` | String はそのまま、Integer は下位8ビットの1文字を足して受け手を返す | `rb_str_append_as_bytes` |
| `grapheme_clusters`・`each_grapheme_cluster`・ブロックつきの `grapheme_clusters` | 書記素の並び。ASCII では `\r\n` だけが2文字で1つ（Unicode の GB3）。ブロックつきは受け手を返し、書き換えできる String では呼んだときの中身を回す | `rb_str_enumerate_grapheme_clusters`（`rb_str_new_frozen` の複製を読む） |

`dump`・`encode`・`scrub` はいつも新しい String を返すので `strFreshNames`（harness/fresh_strings.rb の `FRESH_CALLS`）に、
`grapheme_clusters` は要素が新しい String の配列なので `FRESH_ELEMS` に、`append_as_bytes`・`encode!`・`scrub!` は `MUTATORS` に足した。
`[]=` は Array・Hash の添字の代入と同じ名前なので `MUTATORS` には足さない（足すと配列に代入するだけのプログラムの文字列まで
ヒープに置く。リテラルに書いた `+"..."`・`dup` の String には、これまでどおり使える）。

## 入れなかったもの

- 書き換えできる String の `split`・`scan`・`sub`・`gsub` のブロックつきと、`sub!`・`gsub!` のブロックつき: CRuby はブロックが受け手を
  書き換えて中身の置き場所か長さが変わると RuntimeError（`string modified`）にする。書き換えて元に戻した場合にも起きる
  （`x << "a" * 1000; x.slice!(5..)` で確かめた）ので、ブロックのあとの中身を比べても決められない。書き換えたかどうかを状態に
  持たせるのは意味論の根っこ（`St`）を変えるので、ここではしない
- 単項の `-s`（`-@`）: ast.rb が `neg` に読むので、Integer・Float の符号の反転と分けるには評価器の根っこを変える
- `append_as_bytes` の 128 以上のバイト（正しくない UTF-8 になる）・String でも Integer でもない引数、`[]=` の正規表現・Float の添字・
  String でない値（TypeError か `to_str`）、`encode` のほかの符号化、`b`・`encoding`・`force_encoding`・`unpack`・`to_c`・`to_r`・`to_f`
- 正規表現を使うもの（`=~`・`match`）

## 意味論に入れる場所

- 文字の並びの関数は新しいファイル `StrMiscOps.lean`（`asciiGraphemes`・`strUpdate`・`rangeBegLen`）
- 書き換えのない String のメソッドは新しい `strMiscSend`（`strMiscNames`。`evalSendMore` の String の場合分けに1つ足した）。
  `dump` は `strDump`（`inspectChar?` を使う）
- 書き換えできる String の `[]=`・`append_as_bytes`・`encode!`・`scrub!` は `strOwnO`。`[]=` は代入した値を返すので、`strOwnO` に
  中身を読む前の引数 `raw` を渡すようにした（`s[0] = y` の値は y そのもの）
- `upto` は `strBlockO`、書記素は `strNewElems`・`strBlockItems`・`strSnapItems`
- `builtinMethodNames` の String に上の名前を足した（String を開いてこの名前を定義させない）

## Spinel との差

harness/str_misc_check.rb（固定シード 1 の 300 個）で、次のほかは Spinel が CRuby と同じ値を返した。ランダムな差分テストは
次の形を `--cruby-only` でだけ作る。下書きは非公開 Artifact の reports/ に1件ずつ（束 T40〜T43）。

- `"\r\n"` を Spinel は2つの書記素に分ける（CRuby は1つ）。reports/2026-12-13-str-grapheme-crlf.md、
  回帰は tests/programs/string_grapheme_crlf_spinel_bugs.rb
- 引数なしの `encode` が受け手そのものを返す（あとで受け手を書き換えると結果も変わる）。reports/2026-12-13-str-encode-self.md、
  回帰は string_encode_self_spinel_bugs.rb
- `String#upto` のブロックの `break v` の値を捨てて受け手を返す。reports/2026-12-13-str-upto-break-value.md、
  回帰は string_upto_break_spinel_bugs.rb
- `x[-3..5] = t`・`x[-4...] = t`（始まりが先頭より前）で RangeError にならずに書き換える。
  reports/2026-12-13-str-aset-range-before-start.md、回帰は string_aset_range_spinel_bugs.rb

凍結した定理の主張は変えていない。
