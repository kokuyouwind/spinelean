# spinelean が拾えるプログラムの数: CRuby の bootstraptest（assert_equal の 1694 件）

`harness/coverage.rb bootstrap --update` の生成物（手で編集しない）。版: v4.0.4。意味論のモード: cruby。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 353 | 20.8% |
| 不一致 | 11 | 0.6% |
| fuel 切れ | 0 | 0.0% |
| 意味論の対象外 | 25 | 1.5% |
| 読めない | 1305 | 77.0% |
| 合計 | 1694 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| Kernel のメソッド `set_trace_func` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 195 |
| 必須の引数と既定値つきの引数のほかの引数（rest）はまだありません | 100 |
| Prism::GlobalVariableWriteNode | 67 |
| block on a constant | 67 |
| `*` を使う多重代入（`a, *rest = xs`）はまだありません | 40 |
| `def` のレシーバに書けるのは、モジュールの本体の中の `self`（`def self.f`）だけです | 34 |
| 必須の引数と既定値つきの引数のほかの引数（keywords）はまだありません | 28 |
| 組み込みメソッド `class` は spinelean の Ruby にありません | 28 |
| Prism::DefinedNode | 25 |
| argument Prism::SplatNode | 25 |
| 必須の引数と既定値つきの引数のほかの引数（keyword_rest）はまだありません | 25 |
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

## 不一致（意味論の誤りの候補。11 件のうち先頭 30 件）

- test_block.rb:568
- test_block.rb:584
- test_insns.rb:473
- test_insns.rb:473
- test_method.rb:119
- test_ractor.rb:53
- test_yjit.rb:1743
- test_yjit.rb:1765
- test_yjit.rb:2455
- test_yjit.rb:2549
- test_yjit.rb:4520
