# 正規表現まわりの書き方を、書き換えて読む（2026-12-25）

## 決めたこと

同じ値を返す別の書き方がある形を、読む前に書き換える。`Eval.lean` は変えない。書き換えは `harness/source_rewrite_regexp.rb`（`RegexpFormPass`）。

| 書き方 | 読み方 |
| --- | --- |
| `$+`・`"#$+"` | `$~` の、当たった組のうち最後のもの |
| `$~ = v` | v が nil か MatchData なら入れる。ほかの値は TypeError |
| `Regexp.last_match(式)` | `$~[式]`。Range は TypeError |
| `Regexp.try_convert(x)` | x が Regexp ならそのもの、なければ nil。`to_regexp` という名前が文面にあれば読まない |
| `/#{x}/o` | 書いた場所ごとのグローバル変数に、初めの1回だけ作る |
| `x.is_a?(Regexp)`・`x.is_a?(MatchData)` | `Regexp === x`・`MatchData === x` |
| `RegexpError` | 空の例外クラスを前に置く |

前からある書き換えも広げた。

- `LastMatchPass`: `slice!(re, 組)`、正規表現かもしれない引数の `slice!`・`rpartition`、位置つきの `byteindex`・`byterindex`、`s[re] = v`
- `Regexp.union`: Regexp は `to_s` でつなぐ。1つだけならそのものを返す。つなげない値は CRuby と同じ TypeError

### 直した誤り

- `Regexp.union(:a, "b")` は TypeError なのに、Symbol をつないだ正規表現を返していた。`Regexp.union(/a/i)` は同じ正規表現を返すのに、作り直していた
- 文字列を書き換えるプログラムの `Regexp.union("a.b")` が、意味論の対象外で止まっていた

### 位置つきの `byteindex`

位置はバイトの数なので、文字の数に直して `match`・`rindex` に渡す。文字の途中を指せば、CRuby と同じ IndexError にする。
`byterindex` は、大きすぎる位置を終わりに直してから確かめる。

### `slice!(re, n)` の当たらなかった組

CRuby は `""`、固定した Spinel は nil を返す。意味論の対象外で止める。

## 確かめ方

- `harness/last_match_check.rb`（`make check` の `last-match-check`）に、上の形を足した
- `harness/source_rewrite_check.rb` で、正規表現や `$~` が出てくるテスト 430 本の書き換えの前後を CRuby で比べ、違いがない
- `tests/programs/regexp_forms.rb` は、CRuby・Spinel・意味論で出力が同じ

正規表現が関わる Spinel のテスト 190 本のうち、新しく 14 本が期待どおりの出力になった。
違う出力になったのは `regexp_capture_ceiling.rb` の1本で、番号の付く組が 32 個以上の正規表現を Spinel が断る仕様差による。
正規表現の照合を ASCII でない文字に広げる変更（決定の記録は 2026-12-25-regexp-unicode）は、この形を意味論の対象外にする。

## 読まないもの

- 文字コードを決めるオプション `/…/n`・`/…/e`（11 本）。バイト列の文字列との照合が意味論にない
- `Regexp.linear_time?`（3 本）と `Regexp.timeout`
- 作れない正規表現を `Regexp.new` に渡したときの RegexpError。意味論は、書き方の誤りと、意味論にない書き方を分けていない
- `\K` を含む正規表現。書き換えは通るが、意味論が照合を決めない
- Proc の中の `$~`、変数に入れた `gsub(re)` の Enumerator、Regexp と MatchData の開き直し
