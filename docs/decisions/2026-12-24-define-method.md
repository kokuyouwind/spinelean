# 名前が文面から決まる `define_method` を読む（2026-12-24）

## 決めたこと

`define_method` は、多くの場合、作るメソッドの名前と本体が文面から決まる。そこで、読む前の[書き換え](2026-12-23-source-rewrite.md)に
`DefineMethodPass`（`harness/source_rewrite_define_method.rb`）を足し、その場の `def` にする。`Eval.lean` は変えない。

| 元の形 | 書き換えた後 |
| --- | --- |
| `define_method(:f) { \|x\| next 0 if x < 0; x }` | `def f(x); return 0 if x < 0; x; end` |
| `%i[a b].each { \|n\| define_method("#{n}?") { @s == n } }` | `def a?; @s == :a; end; def b?; @s == :b; end` |
| `attribute :title`（`def self.attribute(n) = define_method(n) { n.to_s }`） | `def title; :title.to_s; end` |
| `Counter.make(3)`（トップレベルの文） | `class Counter; （関数の本体）; end` |

- ブロックを `define_method` に渡すと、proc でも lambda と同じに動く。`next`・`break`・`return` は、どれもメソッドから抜ける `return` にする
- クラスの本体は1度しか動かない。だから、`each` は要素の数だけ並べ、クラスの関数の呼び出しは、関数の本体をその場に並べる。
  関数は、自分のクラス・上のクラス・`extend` したモジュールから探し、候補が1つのときだけ並べる
- 並べた本体のローカル変数は、並べた場所ごとに別のグローバル変数にする。ブロックが覚えた変数を後で書き換えても、同じ変数を読み書きする。
  Symbol・Integer・true・false・nil は、いつ読んでも同じなので、値をそのまま書く
- 名前は、リテラル・式展開・`to_s`・`to_sym`・`upcase`・`downcase`・`capitalize`・`+` から計算する。名前に使う文字列がほかに渡っていて、
  書き換えられるかもしれないときは読まない
- 関数に残る `define_method` は、並べられなかった所から呼ばれたときだけ動く。そこでは対象外で止める
- 同じ所に書いた `attr_reader`・`attr_writer`・`attr_accessor`・`alias_method`・`private` などの引数も、値を決めて並べる

## 読まないとき

- 名前が実行時に決まる形、識別子でも演算子でもない名前（`:"a b"`）
- ブロックの中の `super`（引数なし）・`block_given?`・`binding`、同じ名前の引数（`|_a, _a|`）、変数を調べる `defined?`
- クラスの本体のほかで `each` を回す形、`return`・`yield`・`super`・`@@x` を持つ関数、引数のない `private` の後の関数の呼び出し
- 関数の本体の定数が、並べる先で別の定数になりうるとき
- `class_eval`・`class_exec`・`singleton_class` の中の `define_method`、実行時の値への `define_singleton_method`

## 確かめ方

- `harness/define_method_check.rb`（`make check` の `define-method-check`）: 直接書く形・`each`・クラスの関数を混ぜたランダムなプログラムを作り、書き換えの前後を CRuby で比べる
- `harness/source_rewrite_check.rb`: Spinel のテストで、書き換えの前後を CRuby で比べる
- `tests/programs/` の `define_method_forms.rb`・`class_macro_forms.rb`・`class_macro_computed_names.rb`・`define_method_outer_local.rb`・`unit_methods.rb`

## 見つけた誤り

- 演算子を定義したクラスで `a.==(b, 2)` のように引数を2つ渡すと、書き換えた関数の引数の数が合わず、CRuby にはない ArgumentError になっていた。
  この形があるファイルでは、演算子を書き換えない（読まない）
- Spinel は、引数2つの `each` の中の `define_method` がクラスの本体のローカル変数を読むと、nil を読む（`tests/programs/define_method_outer_local.rb`）

## 数

`define_method` か `define_singleton_method` を含み、これまで一致していなかった Spinel のテスト 356 本のうち、34 本が新しく一致した。不一致はない。
残りの多くは、`private` に引数を渡す形や、メソッドを使った後で開き直すクラスなど、ほかの理由でも読めない。

## あわせて直したこと

`o.class.method(:f).call(…)` の書き換え（`DispatchPass`）は、受け手のクラスを `==` で比べていた。書き換えた文面だけを CRuby で動かすと、
後で定義するクラスの名前で NameError になり、`def self.==` を定義したクラスではその `==` を呼んだ。
呼び出しより前に書いたクラスだけを、`equal?` で比べる。どちらの形も読む側が断るので、これまでの意味論の結果は変わらない。
