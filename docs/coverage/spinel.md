# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.11.29-11034-g3e1072e301。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 4458 | 26.3% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 8 | 0.0% |
| fuel 切れ | 45 | 0.3% |
| 意味論の対象外 | 2380 | 14.1% |
| 読めない | 10030 | 59.3% |
| 合計 | 16921 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 634 |
| モジュールの本体に書いたもののうち、この形はまだありません（`&blk` を使う `def` や、後ろに書いた定義が見えるかもしれない文など） | 505 |
| block on a constant | 392 |
| クラスに使えないメソッド名 | 259 |
| `super` は、継承したクラスのメソッドの中でだけ書けます | 237 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keywords）は、ここでは読めません | 225 |
| 識別子の形でない Symbol（`:"a b"`・`:+` など）はまだありません | 225 |
| `Object` は Ruby の組み込みの名前なので、クラス名にできません | 208 |
| このキーワード引数はまだ読めません（`random:`・`in:` など対応していないもの、受け手のメソッドが文面から決まらないもの） | 147 |
| 組み込みメソッド `method` は spinelean の Ruby にありません | 132 |
| `A::B` の形の定数（`File::SEPARATOR` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます | 108 |
| Prism::DefNode | 99 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keyword_rest）は、ここでは読めません | 99 |
| `Array` は Ruby の組み込みの名前なので、クラス名にできません | 97 |
| `def` のレシーバに書けるのは、モジュール・クラスの本体の中の `self`（`def self.f`）だけです | 89 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| a program with a Bignum literal and rescue/ensure; Spinel may type a value as a Bignum | 92 |
| String#<< with N argument | 70 |
| passing a Proc with & to Array#map | 51 |
| Array#[]= with N argument | 43 |
| equal? of values whose identity is not in the semantics | 43 |
| a range whose ends are not both Integer or Float or String | 42 |
| self outside an instance method | 41 |
| Array#[] with N argument | 40 |
| frozen? of a String without identity | 38 |
| Hash#dup with N argument | 36 |
| String#[] with N argument | 29 |
| passing a Proc with & to a method without a &block parameter | 29 |
| a Rational or Complex part this large in Spinel mode | 26 |
| a proc inside initialize of a value object | 24 |
| String#slice! with N argument | 23 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- method_capture_boxed_arg_typed_hash.rb: Spinel 固有と印のあるテスト: a Hash literal typed by its own keys refuses a key of
- range_each_endless_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- range_first_n_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- rbs_hash_return_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks a Hash
- str_ivar_boxed_store.rb: Spinel 固有と印のあるテスト: 
- typed_str_index_or_write_boxed.rb: Spinel 固有と印のあるテスト: 
