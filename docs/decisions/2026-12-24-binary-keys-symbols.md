# バイナリの文字列のキーと式展開、識別子の形でない Symbol、ブロックつきの sum など（2026-12-24）

読めるのに動かすと意味論の対象外で止まる Spinel のテストは、数え直すと 1,852 本あった。本数の多い理由のうち、`Eval.lean` の小さな変更で
値を決められるものと、見つかっていた値の誤りを、まとめて直した。基準は CRuby 4.0.4。

## 直した値の誤り

| 形 | 前の意味論 | CRuby と、いまの意味論 |
| --- | --- | --- |
| `x = "\x01".b; "#{x}!"` | UTF-8 の文字列（`p` は `"\u0001!"`） | ASCII-8BIT の文字列（`"\x01!"`）。式展開が1つだけの `"#{x}"` は UTF-8 |
| `["a", 4].sum { \|x\| break 8 if x == 4; x }` のように、足せない値の後で抜ける `sum` | 抜けた値の 8 | CRuby は `"a"` を足すところで TypeError。いまの意味論は対象外で止まる |
| `xs.repeated_permutation(2).size`（ブロックなし。`repeated_combination` も） | 配列の長さ | 並べ方の数 |
| `x.is_a?(Later)`・`when Later`（`Later` はまだ定義していないクラス） | `false` | NameError |

## 足したもの

| 形 | 前 | いま |
| --- | --- | --- |
| ASCII でないバイナリの文字列をキーにする Hash | 対象外 | キーの凍った写しを持つ。バイトの並びとエンコーディングで比べる |
| `:+`・`:"a b"`・`:@v` と書いた Symbol | 読めない | 読める。`p` は、引用符が要る名前だけ `:"a b"` と出す |
| 式展開・`to_sym` で作った、識別子の形でない Symbol の `inspect` | 対象外 | 同上。Hash のキーの表示（`"a b": 1`）も |
| `combination(2)`・`permutation`・`cycle` の Enumerator の `size` | 対象外 | 組の数。`cycle` は Infinity か、回数をかけた長さ |
| 配列を渡す `fmt % [a, b]`・`"%d %s" % xs`（`xs` は配列のリテラルを入れた変数） | 対象外 | `format(fmt, a, b)` と同じ |
| ブロックつきの `minmax` | 対象外 | 2つずつ組にして比べる（CRuby の `minmax_ii` の順）。`harness/ast_block_twin.rb` の `sort` への読み替えはやめた |
| Enumerator の `class` | 一部だけ | `cycle`・`min_by`・`each_line` なども Enumerator |
| クラスを定義する前に動くかもしれない所の、クラスの値 | 読めない | 定義の前なら NameError |

## ブロックつきの sum の回し方

前は、ブロックの値を全部集めてから足していた。CRuby は1つずつ足すので、足せない値の後の要素のブロックは動かない。値を足しながら回すと、
`blockLoop`・`hashIterO` についての今ある補題が `sum` に使えなくなる。そこで、繰り返しは値を集める形のままにし、途中で抜けたときだけ、
それまでの値を足せたかを確かめる（`sumLoop`）。最後まで回れば `blockLoop` と同じ結果になる（`sumLoop_of_blockLoop`）ので、今ある補題を
そのまま使える。

## 定義の前のクラス

クラスの定義の直前に、クラスと同じ名前の定数へ代入する文を置いたものとして読む。それより前に動いた文は、意味論が今も持つ「未定義の定数」の
NameError になる。クラスやモジュールの中では、例外の文が `uninitialized constant Holder::Late` になるので、その名前の定数にも代入する。
入れ子のモジュールの中は読まない。`Eval.lean` は変えていないので、証明への影響はない。`rescue Later` だけは、比べるときまで NameError にならないので読まない。

## 演算子を渡す inject

`xs.inject(:+)` は、前と同じく、ブロックつきの形への書き換え（`harness/source_rewrite.rb` の CallPass）で読む。`:+` がそのまま読めるように
なると書き換えが使われず、26 本が対象外に戻った。`harness/ast.rb` がこの形を断って、書き換えに回す。

## 配列を渡す String#%

`evalBinOp` はヒープを読まないので、文字列の値と配列の `%` は対象外のままにした。ここで配列を読むと、`binop_str` などの補題に
「右辺が配列でない」という前提が要る。かわりに `harness/ast.rb` が、右辺が配列とわかる `fmt % ary` の左辺を `dup` し、ヒープの String と
配列の `%`（`strModArrO`）として動かす。`dup` した後で左辺の文字列を書き換えられる形（右辺がメソッドを呼ぶ形）は読み替えない。
`def f(fmt, v) = fmt % v` のように、右辺が配列か決まらない形は対象外で止まる。

## 結果

止まっていたか、上の Symbol かクラスのせいで読めなかった 2,103 本を、変更の前後で比べた。

| 結果 | 本数 |
| --- | --: |
| 対象外から一致 | 37 |
| 読めないから一致 | 20 |
| 読めないから対象外 | 47 |
| 一致から、ほかの結果 | 0 |

前から一致していた 5,190 本も流し、どれも一致のまま。一致した 57 本を理由で分けると、次のとおり。

| 理由 | 本数 | `Eval.lean` の変更 |
| --- | --: | --- |
| 識別子の形でない Symbol のリテラルと `inspect` | 19 | 要る |
| 配列を渡す `String#%` | 9 | 要る |
| ブロックつきの `minmax` | 7 | 要る |
| Enumerator の `class` | 6 | 要る |
| ブロックつきの `Hash#delete`（[min・max の比べる順](2026-12-24-eval-small-fixes.md) で足した分） | 4 | 要る |
| `p` で出せなかった値 | 3 | 要る |
| 定義の前のクラス | 2 | 要らない |
| そのほか（前に入った変更の分を含む） | 7 | — |

## まだ止まるもの

1,862 本（新しく読めるようになって止まる 47 本を含む）。理由は細かく分かれていて、多いものは次のとおり。

| 理由 | 本数 |
| --- | --: |
| 端が数でも文字列でもない Range | 47 |
| 文字列の `frozen?`（書き換えできるかを値が持たない） | 42 |
| 組み込みの値の `equal?` | 39 |
| 大きい Rational・Complex | 36 |
| 引数で受けた文字列などへの `<<` | 35 |
| 値としての `Symbol#to_proc` | 21 |

上の4つは、値の持ち方から変える必要がある。

`Later.new` を定義の前に呼んだときの例外の文は、前から CRuby と違う（`uninitialized constant (Later#initialize)`）。今回は直していない。

## 確かめたこと

- `tests/programs/` の `binary_hash_keys`・`binary_interpolation`・`class_before_definition`・`enumerator_class`・`enumerator_counted_size`・
  `minmax_block`・`string_mod_array`・`sum_block_leave`・`sum_until_stop`・`symbol_inspect_names` は CRuby・Spinel・意味論で一致
- `minmax_block_order`（ブロックに渡す順）と `uncaught_throw_quoted`（`throw :"no no"` の例外の文）は Spinel だけ違う。報告候補の下書きにした
- `harness/byte_str_check.rb` に、式展開と Hash のキーを足した
- Symbol の `inspect` は、記号を含む約 4,000 個の名前で CRuby と一致
