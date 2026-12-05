# spinelean が拾えるプログラムの数: CRuby の bootstraptest（assert_equal の 1694 件）

`harness/coverage.rb bootstrap --update` の生成物（手で編集しない）。版: v4.0.4。意味論のモード: cruby。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 357 | 21.1% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 0 | 0.0% |
| fuel 切れ | 0 | 0.0% |
| 意味論の対象外 | 25 | 1.5% |
| 読めない | 1312 | 77.4% |
| 合計 | 1694 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| Kernel のメソッド `set_trace_func` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 195 |
| 必須の引数と既定値つきの引数のほかの引数（rest）はまだありません | 100 |
| Prism::GlobalVariableWriteNode | 67 |
| block on a constant | 65 |
| `*` を使う多重代入（`a, *rest = xs`）はまだありません | 40 |
| 必須の引数と既定値つきの引数のほかの引数（keywords）はまだありません | 28 |
| 組み込みメソッド `class` は spinelean の Ruby にありません | 28 |
| Prism::DefinedNode | 25 |
| argument Prism::SplatNode | 25 |
| 必須の引数と既定値つきの引数のほかの引数（keyword_rest）はまだありません | 25 |
| `def` のレシーバに書けるのは、モジュールの本体の中の `self`（`def self.f`）だけです | 24 |
| Prism::ImaginaryNode | 22 |
| Prism::RationalNode | 22 |
| 必須の引数と既定値つきの引数のほかの引数（rest, posts）はまだありません | 20 |
| argument Prism::KeywordHashNode | 19 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| passing a Proc with & to a method without a &block parameter | 5 |
| Array#+ is not in the semantics | 4 |
| method Integer#<< is not defined | 3 |
| String#< is not in the semantics | 1 |
| String#<= is not in the semantics | 1 |
| String#> is not in the semantics | 1 |
| String#>= is not in the semantics | 1 |
| String#[] with N argument | 1 |
| String#to_s with N argument | 1 |
| a Hash key other than Integer, String or Symbol | 1 |
| method Integer#[] is not defined | 1 |
| method Integer#size is not defined | 1 |
| method Integer#to_i is not defined | 1 |
| method String#size is not defined | 1 |
| passing a Proc with & to Integer#abs | 1 |
