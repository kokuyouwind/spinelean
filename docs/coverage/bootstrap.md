# spinelean が拾えるプログラムの数: CRuby の bootstraptest（assert_equal の 1694 件）

`harness/coverage.rb bootstrap --update` の生成物（手で編集しない）。版: v4.0.4。意味論のモード: cruby。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 534 | 31.5% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 0 | 0.0% |
| fuel 切れ | 0 | 0.0% |
| 意味論の対象外 | 18 | 1.1% |
| 読めない | 1142 | 67.4% |
| 合計 | 1694 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| Kernel のメソッド `set_trace_func` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 195 |
| block on a constant | 67 |
| 組み込みメソッド `class` は spinelean の Ruby にありません | 47 |
| `*` を使う多重代入（`a, *rest = xs`）はまだありません | 42 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keyword_rest）はまだありません | 34 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（posts）はまだありません | 33 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keywords）はまだありません | 29 |
| `defined?` に書けるのはインスタンス変数（`defined?(@x)`）だけです | 25 |
| 引数なしの `raise`（いま捕まえている例外の投げ直し）はまだありません | 23 |
| Prism::ClassNode | 22 |
| argument Prism::KeywordHashNode | 20 |
| super without arguments in a method with a rest parameter | 18 |
| Kernel のメソッド `eval` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 17 |
| Object.new on a built-in class | 17 |
| `A::B` の形の定数（`File::SEPARATOR` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます | 17 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| passing a Proc with & to a method without a &block parameter | 5 |
| a Hash key other than Integer, String or Symbol | 2 |
| print of an object | 2 |
| Array#join of an array with an object element | 1 |
| String#getbyte with N argument | 1 |
| String#to_s with N argument | 1 |
| Symbol#respond_to? with N argument | 1 |
| method Integer#__send__ is not defined | 1 |
| passing a Proc with & to Array#map | 1 |
| passing a Proc with & to Integer#abs | 1 |
| passing a block to a method with a rest parameter | 1 |
| reassigning the constant CONST | 1 |
