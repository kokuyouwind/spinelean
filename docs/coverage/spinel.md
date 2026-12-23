# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.11.29-11034-g3e1072e301。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 2842 | 16.8% |
| 不一致 | 14 | 0.1% |
| 仕様差 | 5 | 0.0% |
| fuel 切れ | 21 | 0.1% |
| 意味論の対象外 | 1514 | 8.9% |
| 読めない | 12525 | 74.0% |
| 合計 | 16921 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| モジュールの本体に書けるのは、`&blk` を使わない `def`・`def self.f` と定数の代入だけです（モジュールの中の `include` もまだありません） | 721 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 720 |
| block on a constant | 383 |
| 組み込みメソッド `equal?` は spinelean の Ruby にありません | 282 |
| `super` は、継承したクラスのメソッドの中でだけ書けます | 264 |
| `Object` は Ruby の組み込みの名前なので、クラス名にできません | 246 |
| argument Prism::KeywordHashNode | 223 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keywords）は、ここでは読めません | 210 |
| 組み込みメソッド `freeze` は spinelean の Ruby にありません | 192 |
| クラスに使えないメソッド名 | 186 |
| `Array.new(n) { \|i\| ... }`（ブロックつきの `Array.new`）はまだありません | 173 |
| 識別子の形でない Symbol（`:"a b"`・`:+` など）はまだありません | 164 |
| argument Prism::SplatNode | 153 |
| 組み込みメソッド `method` は spinelean の Ruby にありません | 138 |
| `Array` は Ruby の組み込みの名前なので、クラス名にできません | 135 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| a program with a Bignum literal and rescue/ensure; Spinel may type a value as a Bignum | 77 |
| String#<< with N argument | 51 |
| passing a Proc with & to Array#map | 43 |
| self outside an instance method | 33 |
| Array#[] with N argument | 32 |
| a range whose ends are not both Integer or Float or String | 27 |
| passing a Proc with & to a method without a &block parameter | 27 |
| Array#[]= with N argument | 26 |
| the class of a value of class Enumerator | 25 |
| a Rational or Complex part this large in Spinel mode | 23 |
| Hash#dup with N argument | 21 |
| String#[] with N argument | 19 |
| String#slice! with N argument | 19 |
| sum of a value other than Integer and Float | 17 |
| String#% with an object argument | 15 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- method_capture_boxed_arg_typed_hash.rb: Spinel 固有と印のあるテスト: a Hash literal typed by its own keys refuses a key of
- range_each_endless_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- range_first_n_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array

## 不一致（意味論の誤りの候補。14 件のうち先頭 30 件）

- argv_gc.rb
- array_flatten_level_int_range.rb
- enumerable_chain_enumerator.rb
- gc_roots_beyond_array.rb
- hash_transform_duplicate_entry.rb
- hash_transform_values_mutated_key_inside_each.rb
- included_hook_local_per_includer.rb
- int_modulo_float_fmod.rb
- numeric_divide_operand_class.rb
- range_last_n_word_edges.rb
- rational_fdiv_zero_divisor.rb
- slice_length_overflow.rb
- stop_iteration_result_root.rb
- string_charset_invalid_range_message.rb
