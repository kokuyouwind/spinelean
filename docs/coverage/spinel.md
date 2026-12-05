# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.10.25。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 572 | 6.7% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 3 | 0.0% |
| fuel 切れ | 6 | 0.1% |
| 意味論の対象外 | 296 | 3.4% |
| 読めない | 7711 | 89.8% |
| 合計 | 8588 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| 組み込みメソッド `+@` は spinelean の Ruby にありません | 456 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 418 |
| モジュールの本体に書けるのは、`&blk` を使わない `def`・`def self.f` と定数の代入だけです（モジュールの中の `include` もまだありません） | 312 |
| 組み込みメソッド `class` は spinelean の Ruby にありません | 305 |
| `def` のレシーバに書けるのは、モジュールの本体の中の `self`（`def self.f`）だけです | 262 |
| Prism::RegularExpressionNode | 196 |
| 必須の引数と既定値つきの引数のほかの引数（rest）はまだありません | 192 |
| block on a constant | 188 |
| Prism::GlobalVariableWriteNode | 168 |
| 必須の引数と既定値つきの引数のほかの引数（keywords）はまだありません | 147 |
| 組み込みメソッド `nil?` は spinelean の Ruby にありません | 142 |
| constant method ARGV.size | 136 |
| 組み込みメソッド `dup` は spinelean の Ruby にありません | 84 |
| 組み込みメソッド `**` は spinelean の Ruby にありません | 74 |
| `A::B` の形の定数（`Float::INFINITY` など）は、モジュール `M` の本体で代入した定数の `M::K` だけ書けます | 72 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| passing a Proc with & to Array#map | 26 |
| a range whose ends are not both Integer | 24 |
| Array#+ is not in the semantics | 11 |
| method String#<< is not defined | 8 |
| Array#* is not in the semantics | 7 |
| Array#first with N argument | 7 |
| String#% with an object argument | 7 |
| Array#[]= with N argument | 6 |
| passing a Proc with & to a method without a &block parameter | 6 |
| self outside an instance method | 6 |
| integer overflow in a program with while | 5 |
| method String#size is not defined | 5 |
| passing a Proc with & to Array#each | 4 |
| passing a non-Proc value with & | 4 |
| Array#[] with N argument | 3 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- typed_hash_store_refuses_foreign_kind.rb: Spinel が型をつけた Hash に別の種類のキー・値を入れると TypeError（CRuby は入れる）
