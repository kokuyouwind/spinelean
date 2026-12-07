# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.10.25。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 656 | 7.6% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 3 | 0.0% |
| fuel 切れ | 6 | 0.1% |
| 意味論の対象外 | 305 | 3.6% |
| 読めない | 7618 | 88.7% |
| 合計 | 8588 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| 組み込みメソッド `+@` は spinelean の Ruby にありません | 486 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 418 |
| 組み込みメソッド `class` は spinelean の Ruby にありません | 321 |
| モジュールの本体に書けるのは、`&blk` を使わない `def`・`def self.f` と定数の代入だけです（モジュールの中の `include` もまだありません） | 308 |
| `def` のレシーバに書けるのは、モジュールの本体の中の `self`（`def self.f`）だけです | 267 |
| Prism::RegularExpressionNode | 198 |
| block on a constant | 194 |
| 必須の引数と既定値つきの引数のほかの引数（rest）はまだありません | 194 |
| 組み込みメソッド `nil?` は spinelean の Ruby にありません | 149 |
| 必須の引数と既定値つきの引数のほかの引数（keywords）はまだありません | 148 |
| constant method ARGV.size | 139 |
| 組み込みメソッド `dup` は spinelean の Ruby にありません | 86 |
| `A::B` の形の定数（`Float::INFINITY` など）は、モジュール `M` の本体で代入した定数の `M::K` だけ書けます | 76 |
| 組み込みメソッド `**` は spinelean の Ruby にありません | 76 |
| 識別子の形でない Symbol（`:"a b"`・`:+` など）はまだありません | 72 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| passing a Proc with & to Array#map | 27 |
| Array#+ is not in the semantics | 11 |
| method String#<< is not defined | 9 |
| Array#[] with N argument | 8 |
| Array#[]= with N argument | 8 |
| Array#* is not in the semantics | 7 |
| String#% with an object argument | 7 |
| method String#size is not defined | 7 |
| passing a Proc with & to a method without a &block parameter | 7 |
| self outside an instance method | 7 |
| integer overflow in a program with while | 5 |
| a block with one parameter given two or more values | 4 |
| a range whose ends are not both Integer or Float or String | 4 |
| passing a Proc with & to Array#each | 4 |
| passing a non-Proc value with & | 4 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- typed_hash_store_refuses_foreign_kind.rb: Spinel が型をつけた Hash に別の種類のキー・値を入れると TypeError（CRuby は入れる）
