# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.10.25。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 564 | 6.5% |
| 不一致 | 18 | 0.2% |
| fuel 切れ | 6 | 0.1% |
| 意味論の対象外 | 336 | 3.9% |
| 読めない | 7698 | 89.3% |
| 合計 | 8622 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| 組み込みメソッド `+@` は spinelean の Ruby にありません | 460 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 418 |
| 組み込みメソッド `class` は spinelean の Ruby にありません | 318 |
| モジュールの本体に書けるのは、`&blk` を使わない `def`・`def self.f` と定数の代入だけです（モジュールの中の `include` もまだありません） | 313 |
| `def` のレシーバに書けるのは、モジュールの本体の中の `self`（`def self.f`）だけです | 264 |
| block on a constant | 208 |
| Prism::RegularExpressionNode | 200 |
| 必須の引数と既定値つきの引数のほかの引数（rest）はまだありません | 194 |
| Prism::GlobalVariableWriteNode | 171 |
| 必須の引数と既定値つきの引数のほかの引数（keywords）はまだありません | 148 |
| 組み込みメソッド `nil?` は spinelean の Ruby にありません | 144 |
| constant method ARGV.size | 141 |
| 組み込みメソッド `dup` は spinelean の Ruby にありません | 87 |
| 組み込みメソッド `**` は spinelean の Ruby にありません | 85 |
| `A::B` の形の定数（`Float::INFINITY` など）は、モジュール `M` の本体で代入した定数の `M::K` だけ書けます | 74 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| passing a Proc with & to Array#map | 26 |
| a range whose ends are not both Integer | 24 |
| String#initialize before the class is defined | 19 |
| Array#+ is not in the semantics | 11 |
| Array#initialize before the class is defined | 10 |
| method String#<< is not defined | 8 |
| Array#* is not in the semantics | 7 |
| Array#[]= with N argument | 7 |
| Array#first with N argument | 7 |
| String#% with an object argument | 7 |
| integer overflow in a program with while | 6 |
| method String#size is not defined | 6 |
| passing a Proc with & to a method without a &block parameter | 6 |
| method Integer#<< is not defined | 4 |
| passing a Proc with & to Array#each | 4 |

## 不一致（意味論の誤りの候補。18 件のうち先頭 30 件）

- ctor_default_reads_self.rb
- data_with.rb
- default_arg_ivar_value_receiver.rb
- default_args.rb
- hash_const_into_defaulted_param.rb
- inherited_initialize_default_arg.rb
- inherited_method_kwarg_block_self.rb
- masgn_boxed_ivar_slot_mismatch.rb
- poly_recv_default_ivar.rb
- poly_recv_default_ivar_variants.rb
- promote_literal_overflow.rb
- promote_poly_overflow.rb
- range_case_eq_range.rb
- rbs_array_seed_box_violation.rb
- ruby_engine_shadowed_constant.rb
- super_object_initialize.rb
- typed_hash_store_refuses_foreign_kind.rb
- zip_many_operands.rb
