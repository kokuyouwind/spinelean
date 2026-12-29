# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.11.29-11034-g3e1072e301。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 10562 | 62.4% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 35 | 0.2% |
| fuel 切れ | 85 | 0.5% |
| 意味論の対象外 | 2850 | 16.8% |
| 読めない | 3389 | 20.0% |
| 合計 | 16921 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| モジュールの本体に書いたもののうち、この形はまだありません（`&blk` を使う `def` や、後ろに書いた定義が見えるかもしれない文など） | 350 |
| `Object` は Ruby の組み込みの名前なので、クラス名にできません | 171 |
| `super` は、継承したクラスのメソッドの中でだけ書けます | 155 |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 143 |
| class body Prism::SingletonClassNode | 101 |
| Prism::DefNode | 75 |
| Prism::ClassNode | 64 |
| `A::B` の形の定数（`RbConfig::SIZEOF` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます | 56 |
| class body call private | 44 |
| `Array` は Ruby の組み込みの名前なので、クラス名にできません | 41 |
| `def` のレシーバに書けるのは、モジュール・クラスの本体の中の `self`（`def self.f`）だけです | 38 |
| module Kernel reopens a builtin constant | 38 |
| Prism::SingletonClassNode | 37 |
| 継承できるのは、このファイルで前に定義したクラスと例外クラスです（`BasicObject` は継承できません） | 36 |
| `Module` は Ruby の組み込みの名前なので、クラス名にできません | 35 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| NilClass#%oom:Kernel method require without a receiver with N argument | 255 |
| NilClass#%oom:block on a constant with N argument | 84 |
| NilClass#%oom:Thread whose result may depend on the order of switches with N argument | 70 |
| NilClass#%oom:argument Prism::KeywordHashNode with N argument | 34 |
| NilClass#%oom:constant method IO.pipe with N argument | 34 |
| NilClass#%oom:undefined method ffi_func without a receiver with N argument | 29 |
| NilClass#%oom:Kernel method require_relative without a receiver with N argument | 28 |
| equal? of values whose identity is not in the semantics | 25 |
| frozen? of a String without identity | 24 |
| NilClass#%oom:constant method Process.pid with N argument | 20 |
| NilClass#%oom:a value with a conversion method with N argument | 19 |
| NilClass#%oom:block on define_method without a receiver with N argument | 18 |
| NilClass#%oom:constant M that is not assigned in this file with N argument | 15 |
| NilClass#%oom:constant method ENV.[]= with N argument | 15 |
| NilClass#%oom:predefined global variable $stdout with N argument | 15 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- class_value_method_call.rb: クラスの値から取った Method の呼び出しが NoMethodError になる（CRuby は呼べる）
- compile_time_attribute_singular.rb: Spinel だけにある宣言 attribute を使う（CRuby は NoMethodError）
- compile_time_attributes.rb: Spinel だけにある宣言 attribute を使う（CRuby は NoMethodError）
- compiler_state_string_slots.rb: Spinel だけにある宣言 compiler_state_int・compiler_state_str を使う（CRuby は NoMethodError）
- defer_refusals_source_marker.rb: Spinel 固有と印のあるテスト: Spinel refuses Proc#ruby2_keywords and this file defers the refusal to run time; CRuby's ruby2_keywords answers the proc and raises nothing
- enum_slice_pattern_const_deep_parent.rb: Spinel 固有と印のあるテスト: a path of two segments under a call in the pattern of slice_after/slice_before leaves the eager to_a route unused and raises NoMethodError, where CRuby returns []
- hash_merge_into_refuses_foreign_kind.rb: Spinel 固有と印のあるテスト: CRuby's Hash takes every key; a hash Spinel typed narrower raises instead of dropping the entry
- instance_eval_stored_block_ambiguous.rb: Spinel 固有と印のあるテスト: each block below reaches instance_eval through a table Spinel cannot trace to its literal, so the run-time check raises NotImplementedError where CRuby runs the block
- instance_eval_stored_block_param_ambiguous.rb: Spinel 固有と印のあるテスト: each block below reaches instance_eval through a table passed in a way Spinel cannot trace to its literal, so the run-time check raises NotImplementedError where CRuby runs the block
- int_overflow_const_divisor.rb: Spinel 固有と印のあるテスト: the default Integer overflow policy raises RangeError.
- int_shr_negative_literal_raises.rb: Spinel 固有と印のあるテスト: the default Integer overflow policy raises RangeError.
- io_buffer_set_value_inline.rb: 書き込めない IO::Buffer に負の位置で書くときの例外が、期待する出力では AccessError、CRuby 4.0.4 では ArgumentError
- io_buffer_write_answers.rb: IO::Buffer#set_values の引数がいくつも誤っているときに先に調べるものと、解放した IO::Buffer の and! などの答えが、期待する出力と CRuby 4.0.4 で違う
- io_offset_nil_wording.rb: pread(nil, 0) の例外の文が、期待する出力と CRuby 4.0.4 で違う
- iobuffer_bitop_overlap.rb: Spinel 固有と印のあるテスト: CRuby 4.x raises IO::Buffer::MaskError on same-buffer overlapping in-place and!/or!/xor!; Spinel evaluates overlapping and aliased MAP_SHARED in-place bitwise ops sequentially byte-by-byte.
- lazy_each_block_answers_nil.rb: Lazy の each の値が、期待する出力では nil、CRuby 4.0.4 では元の配列
- marshal_struct_object_record.rb: Spinel 固有と印のあるテスト: CRuby raises ArgumentError (dump format error) for an `o` record that names a Struct or Data class; Spinel wrote records that way before it wrote `S`, and still loads them
- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- method_capture_boxed_arg_typed_hash.rb: Spinel 固有と印のあるテスト: a Hash literal typed by its own keys refuses a key of
- minmax_comparison_order.rb: 種類の混ざった配列の min・max で、比べられない2つを書く順が、期待する出力と CRuby 4.0.4 で違う
- minmax_static_literal_order.rb: 種類の混ざった配列の min・max で、比べられない2つを書く順が、期待する出力と CRuby 4.0.4 で違う
- nested_table_boxed_by_reference.rb: Spinel が型をつけた配列に別の種類の値を入れると TypeError（CRuby は入れる）
- param_index_store_refuses_foreign_kind.rb: Spinel 固有と印のあるテスト: a typed array reached through an unfollowed path refuses a foreign kind, where CRuby stores it
- poly_int_gcd_lcm_overflow_raises.rb: Spinel 固有と印のあるテスト: fixed-width overflow raises instead of promoting to Bignum.
- range_each_endless_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- range_first_n_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- rbs_hash_return_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks a Hash
- ruby_engine_shadowed_constant.rb: モジュールの中に RUBY_ENGINE があると、トップレベルの RUBY_ENGINE もその値になる（CRuby は処理系の名前）
- str_ivar_boxed_store.rb: Spinel 固有と印のあるテスト: 
- str_method_nil_arg_no_segv.rb: nil への単項の `+` が nil になる（CRuby は NoMethodError）
- struct_super_conversions_alias_fwd_block.rb: Spinel 固有と印のあるテスト: a block given to an alias of a `...` forwarder reaches Struct#to_h through the bare super, so the member conversion is not taken and the super raises NoMethodError as before, where CRuby answers {x: 2}; what matters is that the block is never dropped for a wrong answer
- struct_super_conversions_method_fwd_block.rb: Spinel 固有と印のあるテスト: a block given to a Method of a `...` forwarder reaches Struct#to_h through the bare super, so the member conversion is not taken and the super raises NoMethodError as before, where CRuby answers {x: 2}; what matters is that the block is never dropped for a wrong answer
- typed_array_store_refuses_foreign_kind.rb: Spinel 固有と印のあるテスト: 
- typed_str_index_or_write_boxed.rb: Spinel 固有と印のあるテスト: 
