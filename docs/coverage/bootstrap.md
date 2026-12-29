# spinelean が拾えるプログラムの数: CRuby の bootstraptest（assert_equal の 1686 件）

`harness/coverage.rb bootstrap --update` の生成物（手で編集しない）。版: v4.0.4。意味論のモード: cruby。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 1414 | 83.9% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 0 | 0.0% |
| fuel 切れ | 8 | 0.5% |
| 意味論の対象外 | 184 | 10.9% |
| 読めない | 80 | 4.7% |
| 合計 | 1686 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| block on a constant | 7 |
| `Object` は Ruby の組み込みの名前なので、クラス名にできません | 4 |
| `super` は、継承したクラスのメソッドの中でだけ書けます | 4 |
| Ruby が暗黙に呼ぶフックのうち `def self.const_missing` はまだ読めません（読めるのは、クラスの `inherited`・`method_added`・`singleton_method_added` と、モジュールの `included`・`extended`。`prepended` などは、動く所が文面から全部わかるとき） | 3 |
| `Array` は Ruby の組み込みの名前なので、クラス名にできません | 3 |
| class body call define_method | 3 |
| 継承できるのは、このファイルで前に定義したクラスと例外クラスです（`String` は継承できません） | 3 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 2 |
| Prism::ClassNode | 2 |
| Prism::DefNode | 2 |
| `*` を使う多重代入（`a, *rest = xs`）のうち、この形はまだありません | 2 |
| `Module` は Ruby の組み込みの名前なので、クラス名にできません | 2 |
| `NilClass` は Ruby の組み込みの名前なので、クラス名にできません | 2 |
| `TrueClass` は Ruby の組み込みの名前なので、クラス名にできません | 2 |
| `def` のレシーバに書けるのは、モジュール・クラスの本体の中の `self`（`def self.f`）だけです | 2 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| NilClass#%oom:block on a constant with N argument | 43 |
| NilClass#%oom:Thread whose result may depend on the order of switches with N argument | 20 |
| NilClass#%oom:constant method File.write with N argument | 7 |
| NilClass#%oom:Kernel method eval without a receiver with N argument | 5 |
| NilClass#%oom:constant method Hash.rubyN_keywords_hash with N argument | 4 |
| NilClass#%oom:constant path Ractor::Port | 4 |
| NilClass#%oom:Kernel method binding without a receiver with N argument | 3 |
| NilClass#%oom:Prism::DefNode with N argument | 3 |
| NilClass#%oom:an instance variable name that is not in this file with N argument | 3 |
| NilClass#%oom:constant method Ractor.current with N argument | 3 |
| NilClass#%oom:pack of non-ASCII bytes into an ASCII-only buffer with N argument | 3 |
| NilClass#%oom:rescue class SyntaxError | 3 |
| NilClass#%oom:& on a constant receiver with N argument | 2 |
| NilClass#%oom:Kernel method require without a receiver with N argument | 2 |
| NilClass#%oom:Object.new on a built-in class with N argument | 2 |
