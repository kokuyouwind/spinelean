# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.10.25。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 1688 | 19.7% |
| 不一致 | 18 | 0.2% |
| 仕様差 | 3 | 0.0% |
| fuel 切れ | 14 | 0.2% |
| 意味論の対象外 | 679 | 7.9% |
| 読めない | 6186 | 72.0% |
| 合計 | 8588 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| 組み込みメソッド `class` は spinelean の Ruby にありません | 381 |
| モジュールの本体に書けるのは、`&blk` を使わない `def`・`def self.f` と定数の代入だけです（モジュールの中の `include` もまだありません） | 325 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 322 |
| constant method ARGV.size | 216 |
| block on a constant | 202 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keywords）はまだありません | 180 |
| Ruby があらかじめ定める `$!` はまだありません | 124 |
| argument Prism::KeywordHashNode | 118 |
| 組み込みメソッド `equal?` は spinelean の Ruby にありません | 116 |
| 識別子の形でない Symbol（`:"a b"`・`:+` など）はまだありません | 111 |
| 組み込みメソッド `freeze` は spinelean の Ruby にありません | 85 |
| クラスに使えないメソッド名 | 70 |
| `A::B` の形の定数（`File::SEPARATOR` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます | 69 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keyword_rest）はまだありません | 68 |
| constant method Process.pid | 67 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| the class of a value of another class | 29 |
| String#scan with a block on a mutable String | 27 |
| a program with a Bignum literal and rescue/ensure; Spinel may type a value as a Bignum | 23 |
| passing a Proc with & to Array#map | 20 |
| passing a Proc with & to a method without a &block parameter | 18 |
| self outside an instance method | 18 |
| Array#[]= with N argument | 13 |
| Array#[] with N argument | 12 |
| a Rational or Complex part this large in Spinel mode | 12 |
| String#slice! with N argument | 11 |
| String#% with an object argument | 10 |
| String#[] with N argument | 10 |
| a Hash key other than Integer, String or Symbol | 10 |
| Hash#dup with N argument | 9 |
| String#<< with N argument | 9 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- typed_hash_store_refuses_foreign_kind.rb: Spinel が型をつけた Hash に別の種類のキー・値を入れると TypeError（CRuby は入れる）

## 不一致（意味論の誤りの候補。18 件のうち先頭 30 件）

- celled_op_assign_types.rb
- float_rational_arith.rb
- hoisted_read_after_nil_store.rb
- int_case_eq_rational.rb
- int_hash_nil_key_lookup.rb
- int_hash_opw_foreign_key.rb
- integer_rational_complex_ops.rb
- issue_2918.rb
- issue_3067.rb
- issue_3298.rb
- issue_3306_shared_strarray_insert_delete_at.rb
- issue_3326_seeded_strarray_clear.rb
- range_boxed_step_bsearch.rb
- range_bsearch_beginless_endless.rb
- range_bsearch_beginless_endless_int32.rb
- range_bsearch_float.rb
- rational_opassign_and_destructured_range.rb
- time_operator_assignment.rb
