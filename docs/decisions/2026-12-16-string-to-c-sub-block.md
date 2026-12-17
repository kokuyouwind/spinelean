# String の to_c、書き換えできる String のブロックつき sub、ブロックなしの gsub の Enumerator（2026-12-16）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続き。
前の PR（docs/decisions/2026-12-16-struct-string-more.md）が「入れなかったもの」に残した String のブロックつきのメソッドと `to_c` から、
値だけで CRuby と同じに決まるものを選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。
評価器の規則（`eval`）は変えず、メソッドの表と組み込みのメソッドの計算だけを足した。

## 足すもの

| 呼び出し | 意味論 | CRuby 4.0.4 |
| --- | --- | --- |
| `s.to_c`（String） | 先頭の空白を飛ばし、符号・数・`i`（`I`・`j`・`J`）・2つ目の数を読む。読めたところまでの数で Complex を作る。数は `/` を含めば Rational、`.`・`e`・`E` を含めば Float、ほかは Integer。分母が 0 なら ZeroDivisionError | `string_to_c` → `parse_comp`・`read_comp`・`str2num` |
| `s.sub(pat) { \|m\| ... }`（書き換えできる String） | 呼んだときの中身の複製を `.str` の `sub` と同じに置き換える。ブロックが受け手を書き換えても結果は変わらない | `rb_str_sub` は `str_duplicate` した複製に `rb_str_sub_bang` を呼ぶ |
| `s.gsub(pat)`（ブロックなし、書き換えのない String） | `gsub` とパターンを覚えた Enumerator。回すと当たったところを順にブロックに渡し、置き換えた文字列を返す。`size` は nil | `str_gsub` の `RETURN_ENUMERATOR` |

`to_c` の読み取りは `lean/SpinelSem/StrToCOps.lean` に、complex.c の関数をそのまま写した（作業用の場所 `b` に数の文字を写し、
読めなかった部分の前の1文字を捨てる。`read_digits` は `_` で終わると `_` の並びの1つ前まで戻る）。そのため `"1e+"` は
`1e` を Float に読んで `(1.0+0i)`、`"1_i"` は `1` の位置まで戻って `i` を読まずに `(1+0i)` になる。極形式（`1@2`）は
`cos`・`sin` の丸めが要るので意味論の対象外。

## 入れなかったもの

- 書き換えできる String のブロックつきの `scan`・`split`・`gsub`・`sub!`・`gsub!`・`unpack` と、書き換えできる String の
  ブロックなしの `gsub(pat)`: CRuby はブロックが受け手を書き換えたかを中身の置き場所で調べる（`str_mod_check`）。
  ブロックの中で伸ばしてから元の中身に戻すと、中身は同じでも置き場所が変わって RuntimeError になる（`x << "a" * 100;
  x.slice!(5..-1)` で確かめた。短い変更なら置き場所は変わらず続く）。意味論のヒープ（`strBuf`）は書き換えた回数を持たないので、
  ブロックが書き換えたかを値から決められない。`unpack` は書き換えを調べず、古い置き場所を読み続ける
- ブロックなしの `gsub!(pat)`: 受け手が書き換えできる String でなければならず、上と同じ理由で対象外
- Struct の `sort { }`: 前の PR と同じく対象外（ブロックが全前順序にならない比べ方で、結果が qsort の比べる順しだい）
- 引数つきの `nil.rationalize(x)`: `harness/ast.rb` が `rationalize` を引数なしのときだけ読む（Float#rationalize の引数の
  `abs` を問い合わせるため。docs/decisions/2026-12-16-complex-polar-float-rat.md）。受け手が nil かは読むときにはわからない

## Spinel との違い

Spinel（固定版）の `String#to_c` は CRuby と次の点で違う（`2026-12-16-string-to-c-parse.md`）。

- `I`・`j`・`J` を虚数の印に読まない（`"2j"` が `(2+0i)`、`"1-I"` が `(1+0i)`）
- `_` を読まない（`"1_000"` が `(1+0i)`）
- 分数を Float にする（`"1/2"` が `(0.5+0i)`）。指数のある数を Integer で表示する（`"1.5e3"` が `(1500+0i)`）。`-0.0` の符号を落とす
- int64 を越える整数を Float にする

そこで Spinel モードの意味論は、数字・符号・`i`・空白だけの文字列で、実部と虚部が int64 に入るものだけを扱い、ほかは対象外にする。

## 確かめたこと

テストプログラムで CRuby・Spinel・意味論を比べる。

- Spinel と一致するもの: tests/programs/string_to_c.rb・string_sub_block_mutable.rb・string_gsub_enumerator.rb
- Spinel のバグの回帰: string_to_c_spinel_bugs.rb

`to_c` の読み取りは、上の境目の形（`"1e+"`・`"1_2__3i"`・`"1@-"`・`"1+2/0"` など 50 個）で CRuby と同じ結果になることを確かめた。
