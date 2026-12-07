# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.10.25。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 770 | 9.0% |
| 不一致 | 1 | 0.0% |
| 仕様差 | 3 | 0.0% |
| fuel 切れ | 7 | 0.1% |
| 意味論の対象外 | 366 | 4.3% |
| 読めない | 7441 | 86.6% |
| 合計 | 8588 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 418 |
| 組み込みメソッド `class` は spinelean の Ruby にありません | 329 |
| モジュールの本体に書けるのは、`&blk` を使わない `def`・`def self.f` と定数の代入だけです（モジュールの中の `include` もまだありません） | 309 |
| `def` のレシーバに書けるのは、モジュールの本体の中の `self`（`def self.f`）だけです | 273 |
| Prism::RegularExpressionNode | 220 |
| block on a constant | 205 |
| 必須の引数と既定値つきの引数のほかの引数（rest）はまだありません | 194 |
| constant method ARGV.size | 172 |
| 組み込みメソッド `nil?` は spinelean の Ruby にありません | 157 |
| 必須の引数と既定値つきの引数のほかの引数（keywords）はまだありません | 149 |
| 識別子の形でない Symbol（`:"a b"`・`:+` など）はまだありません | 83 |
| `A::B` の形の定数（`Float::INFINITY` など）は、モジュール `M` の本体で代入した定数の `M::K` だけ書けます | 77 |
| 組み込みメソッド `**` は spinelean の Ruby にありません | 77 |
| Prism::CaseMatchNode | 74 |
| argument Prism::KeywordHashNode | 71 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| passing a Proc with & to Array#map | 30 |
| String#<< with N argument | 17 |
| Array#+ is not in the semantics | 11 |
| passing a Proc with & to a method without a &block parameter | 10 |
| Array#[] with N argument | 9 |
| Array#[]= with N argument | 9 |
| Array#concat with N argument | 8 |
| String#% with an object argument | 8 |
| Array#* is not in the semantics | 7 |
| self outside an instance method | 7 |
| String#[] with N argument | 6 |
| a range whose ends are not both Integer or Float or String | 6 |
| Array#clear with N argument | 5 |
| a block with one parameter given two or more values | 5 |
| integer overflow in a program with while | 5 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- typed_hash_store_refuses_foreign_kind.rb: Spinel が型をつけた Hash に別の種類のキー・値を入れると TypeError（CRuby は入れる）

## 不一致（意味論の誤りの候補。1 件のうち先頭 30 件）

- inlined_setjmp_string_alias.rb
