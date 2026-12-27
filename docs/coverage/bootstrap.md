# spinelean が拾えるプログラムの数: CRuby の bootstraptest（assert_equal の 1686 件）

`harness/coverage.rb bootstrap --update` の生成物（手で編集しない）。版: v4.0.4。意味論のモード: cruby。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 1409 | 83.6% |
| 不一致 | 1 | 0.1% |
| 仕様差 | 0 | 0.0% |
| fuel 切れ | 7 | 0.4% |
| 意味論の対象外 | 26 | 1.5% |
| 読めない | 243 | 14.4% |
| 合計 | 1686 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| block on a constant | 45 |
| どの順に切り替わっても結果が同じだと、文面から言えないスレッドです | 20 |
| Kernel のメソッド `eval` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 8 |
| constant method File.write | 7 |
| `A::B` の形の定数（`File::SEPARATOR` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます | 6 |
| Prism::DefNode | 5 |
| Kernel のメソッド `itself` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 4 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 4 |
| `Object` は Ruby の組み込みの名前なので、クラス名にできません | 4 |
| `super` は、継承したクラスのメソッドの中でだけ書けます | 4 |
| constant method Ractor.current | 4 |
| Kernel のメソッド `binding` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 3 |
| Prism::ClassNode | 3 |
| Ruby が暗黙に呼ぶフックのうち `def self.const_missing` はまだ読めません（読めるのは、クラスの `inherited`・`method_added`・`singleton_method_added` と、モジュールの `included`・`extended`。`prepended` などは、動く所が文面から全部わかるとき） | 3 |
| `Array` は Ruby の組み込みの名前なので、クラス名にできません | 3 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| NilClass#%oom:an instance variable name that is not in this file with N argument | 3 |
| NilClass#%oom:pack of non-ASCII bytes into an ASCII-only buffer with N argument | 2 |
| NilClass#%oom:the files of a directory that the program did not make with N argument | 2 |
| Array | 1 |
| FrozenError#backtrace of a raised exception | 1 |
| IndexError#backtrace of a raised exception | 1 |
| NilClass#%oom:*x with more than N elements with N argument | 1 |
| NilClass#%oom:IO#reopen with N argument | 1 |
| NilClass#%oom:Method of a method of Class with N argument | 1 |
| NilClass#%oom:Thread#group with N argument | 1 |
| NilClass#%oom:Thread#join with a time limit with N argument | 1 |
| NilClass#%oom:Thread#kill with N argument | 1 |
| NilClass#%oom:a Thread that ends with a locked Mutex with N argument | 1 |
| NilClass#%oom:a value with a conversion method with N argument | 1 |
| NilClass#%oom:instance_variable_set of a value that is not an object of a class in this file with N argument | 1 |

## 不一致（意味論の誤りの候補。1 件のうち先頭 30 件）

- test_yjit.rb:1843
