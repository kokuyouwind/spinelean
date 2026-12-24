# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.11.29-11034-g3e1072e301。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 5149 | 30.4% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 10 | 0.1% |
| fuel 切れ | 45 | 0.3% |
| 意味論の対象外 | 2019 | 11.9% |
| 読めない | 9698 | 57.3% |
| 合計 | 16921 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 634 |
| モジュールの本体に書いたもののうち、この形はまだありません（`&blk` を使う `def` や、後ろに書いた定義が見えるかもしれない文など） | 503 |
| block on a constant | 389 |
| クラスに使えないメソッド名 | 271 |
| `super` は、継承したクラスのメソッドの中でだけ書けます | 237 |
| 識別子の形でない Symbol（`:"a b"`・`:+` など）はまだありません | 235 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keywords）は、ここでは読めません | 225 |
| `Object` は Ruby の組み込みの名前なので、クラス名にできません | 194 |
| このキーワード引数はまだ読めません（`random:`・`in:` など対応していないもの、受け手のメソッドが文面から決まらないもの） | 160 |
| `A::B` の形の定数（`File::SEPARATOR` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます | 111 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keyword_rest）は、ここでは読めません | 103 |
| Prism::DefNode | 102 |
| `Array` は Ruby の組み込みの名前なので、クラス名にできません | 91 |
| `define_method` はこのファイルで定義したメソッドではないので、ブロックを渡せません | 88 |
| `def` のレシーバに書けるのは、モジュール・クラスの本体の中の `self`（`def self.f`）だけです | 87 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| a program with a Bignum literal and rescue/ensure; Spinel may type a value as a Bignum | 94 |
| equal? of values whose identity is not in the semantics | 46 |
| a range whose ends are not both Integer or Float or String | 45 |
| passing a Proc with & to a method without a &block parameter | 42 |
| self outside an instance method | 42 |
| frozen? of a String without identity | 41 |
| String#<< with N argument | 34 |
| passing a Proc with & to Array#map | 32 |
| a Rational or Complex part this large in Spinel mode | 25 |
| a proc inside initialize of a value object | 22 |
| String#% with an object argument | 20 |
| passing a Proc with & to Array#each | 19 |
| passing a non-Proc value with & | 17 |
| String#encoding of an ASCII-only string | 16 |
| sum of a value other than Integer and Float | 16 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- class_value_method_call.rb: クラスの値から取った Method の呼び出しが NoMethodError になる（CRuby は呼べる）
- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- method_capture_boxed_arg_typed_hash.rb: Spinel 固有と印のあるテスト: a Hash literal typed by its own keys refuses a key of
- range_each_endless_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- range_first_n_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- rbs_hash_return_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks a Hash
- str_ivar_boxed_store.rb: Spinel 固有と印のあるテスト: 
- typed_array_store_refuses_foreign_kind.rb: Spinel 固有と印のあるテスト: 
- typed_str_index_or_write_boxed.rb: Spinel 固有と印のあるテスト: 
