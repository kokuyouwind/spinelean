# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.11.29-11034-g3e1072e301。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 3209 | 19.0% |
| 不一致 | 10 | 0.1% |
| 仕様差 | 7 | 0.0% |
| fuel 切れ | 31 | 0.2% |
| 意味論の対象外 | 1696 | 10.0% |
| 読めない | 11968 | 70.7% |
| 合計 | 16921 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| モジュールの本体に書けるのは、`&blk` を使わない `def`・`def self.f` と定数の代入だけです（モジュールの中の `include` もまだありません） | 731 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 627 |
| block on a constant | 407 |
| `super` は、継承したクラスのメソッドの中でだけ書けます | 265 |
| `Object` は Ruby の組み込みの名前なので、クラス名にできません | 248 |
| argument Prism::KeywordHashNode | 234 |
| 組み込みメソッド `freeze` は spinelean の Ruby にありません | 220 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keywords）は、ここでは読めません | 219 |
| クラスに使えないメソッド名 | 196 |
| 識別子の形でない Symbol（`:"a b"`・`:+` など）はまだありません | 171 |
| argument Prism::SplatNode | 155 |
| 組み込みメソッド `method` は spinelean の Ruby にありません | 144 |
| `Array` は Ruby の組み込みの名前なので、クラス名にできません | 137 |
| `A::B` の形の定数（`File::SEPARATOR` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます | 131 |
| 組み込みメソッド `frozen?` は spinelean の Ruby にありません | 102 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| a program with a Bignum literal and rescue/ensure; Spinel may type a value as a Bignum | 80 |
| String#<< with N argument | 62 |
| passing a Proc with & to Array#map | 47 |
| Array#[] with N argument | 35 |
| self outside an instance method | 35 |
| Array#[]= with N argument | 34 |
| a range whose ends are not both Integer or Float or String | 33 |
| passing a Proc with & to a method without a &block parameter | 28 |
| a Rational or Complex part this large in Spinel mode | 24 |
| Hash#dup with N argument | 23 |
| equal? of values whose identity is not in the semantics | 23 |
| String#[] with N argument | 22 |
| String#slice! with N argument | 20 |
| String#% with an object argument | 17 |
| sum of a value other than Integer and Float | 17 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- method_capture_boxed_arg_typed_hash.rb: Spinel 固有と印のあるテスト: a Hash literal typed by its own keys refuses a key of
- range_each_endless_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- range_first_n_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- str_ivar_boxed_store.rb: Spinel 固有と印のあるテスト: 
- typed_str_index_or_write_boxed.rb: Spinel 固有と印のあるテスト: 

## 不一致（意味論の誤りの候補。10 件のうち先頭 30 件）

- array_flatten_level_int_range.rb
- hash_transform_duplicate_entry.rb
- hash_transform_values_mutated_key_inside_each.rb
- included_hook_local_per_includer.rb
- int_modulo_float_fmod.rb
- numeric_divide_operand_class.rb
- range_last_n_word_edges.rb
- rational_fdiv_zero_divisor.rb
- stop_iteration_result_root.rb
- string_charset_invalid_range_message.rb
