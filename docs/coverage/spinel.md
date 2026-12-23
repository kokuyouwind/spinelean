# spinelean が拾えるプログラムの数: Spinel のテスト（/opt/spinel/test）

`harness/coverage.rb spinel --update` の生成物（手で編集しない）。版: 2026.11.29-11034-g3e1072e301。意味論のモード: spinel。

| 分類 | 件数 | 割合 |
| --- | ---: | ---: |
| 一致 | 4270 | 25.2% |
| 不一致 | 0 | 0.0% |
| 仕様差 | 8 | 0.0% |
| fuel 切れ | 40 | 0.2% |
| 意味論の対象外 | 2195 | 13.0% |
| 読めない | 10408 | 61.5% |
| 合計 | 16921 | 100.0% |

## 読めないの理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| Kernel のメソッド `require` は spinelean の Ruby にありません（出力は `puts`・`p`・`print`・`printf`） | 634 |
| モジュールの本体に書けるのは、`&blk` を使わない `def`・`def self.f` と定数の代入だけです | 603 |
| block on a constant | 382 |
| クラスに使えないメソッド名 | 266 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keywords）は、ここでは読めません | 238 |
| argument Prism::KeywordHashNode | 234 |
| `super` は、継承したクラスのメソッドの中でだけ書けます | 231 |
| 識別子の形でない Symbol（`:"a b"`・`:+` など）はまだありません | 212 |
| `Object` は Ruby の組み込みの名前なので、クラス名にできません | 206 |
| 組み込みメソッド `method` は spinelean の Ruby にありません | 130 |
| `A::B` の形の定数（`File::SEPARATOR` など。Float の定数と `Math::PI`・`Math::E` は書けます）は、モジュール・クラス `M` の本体で代入した定数の `M::K` だけ書けます | 105 |
| method name == | 102 |
| `Array` は Ruby の組み込みの名前なので、クラス名にできません | 97 |
| string that is not valid UTF-8 | 97 |
| 必須の引数・既定値つきの引数・rest 引数（`*args`）・`&blk` のほかの引数（keyword_rest）は、ここでは読めません | 97 |

## 意味論の対象外の理由（多い順に 15 件）

| 理由 | 件数 |
| --- | ---: |
| a program with a Bignum literal and rescue/ensure; Spinel may type a value as a Bignum | 89 |
| String#<< with N argument | 67 |
| passing a Proc with & to Array#map | 51 |
| self outside an instance method | 44 |
| Array#[]= with N argument | 42 |
| equal? of values whose identity is not in the semantics | 42 |
| Array#[] with N argument | 39 |
| a range whose ends are not both Integer or Float or String | 39 |
| Hash#dup with N argument | 37 |
| frozen? of a String without identity | 34 |
| String#[] with N argument | 26 |
| a Rational or Complex part this large in Spinel mode | 26 |
| passing a Proc with & to a method without a &block parameter | 26 |
| a proc inside initialize of a value object | 23 |
| String#slice! with N argument | 22 |

## 仕様差（期待する出力が Spinel 固有の挙動）

- masgn_boxed_ivar_slot_mismatch.rb: Spinel が型をつけたインスタンス変数に別の種類の値を入れると TypeError（CRuby は入れる）
- method_capture_boxed_arg_typed_hash.rb: Spinel 固有と印のあるテスト: a Hash literal typed by its own keys refuses a key of
- range_each_endless_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- range_first_n_past_word_raises.rb: Spinel 固有と印のあるテスト: an Integer result past the word raises in the default mode.
- rbs_array_seed_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks an Array
- rbs_hash_return_box_violation.rb: Spinel 固有と印のあるテスト: the annotations are false; Spinel checks a Hash
- str_ivar_boxed_store.rb: Spinel 固有と印のあるテスト: 
- typed_str_index_or_write_boxed.rb: Spinel 固有と印のあるテスト: 
