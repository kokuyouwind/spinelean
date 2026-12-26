# 差分テストの道具の名前と、読むプログラムの名前を分ける（2026-12-26）

## きっかけ

`docs/coverage/spinel.md` を数え直したところ、Spinel のテスト `unless_return_path_hash.rb` が、`bin/spinelean run` では一致するのに、
`harness/coverage.rb` では「読めない」になった。

原因は、`harness/coverage.rb` のトップレベルの `def classify`。Ruby はトップレベルの def を Object の private メソッドにする。読む側
（`harness/ast.rb`・`harness/source_rewrite*.rb`）は、組み込みのメソッドかどうかを `Object.private_method_defined?` で調べるので、
テストの `def self.classify` を組み込みのメソッドの置き換えと取り違えて、書き換えをやめていた。

`harness/runners.rb` にも `def run` があり、こちらは `bin/spinelean` でも起きる。`def self.run` をトップレベルに書いたプログラムと、
下のクラスだけが定義する `run` を上のクラスから呼ぶプログラムが、読めなかった。

## 決めたこと

- `runners.rb` の `run` を `run_process`、`source_rewrite_check.rb` の `run` を `run_text` に変える。残りの名前（`run_cruby` など）は、ふつうの
  プログラムが使う名前ではないので、そのままにする
- `coverage.rb` の `classify`・`normalize`・`first_problem` は、モジュール `Classifier` に入れる
- 読む側の約50か所の調べ方は変えない。組み込みの名前を1つの表から読む形にすれば、名前の付け方に頼らずに済む。ただし、書き換えのほとんどに触る
  ことになり、いま困っているテストはない

Spinel のテストのうち、道具の名前と同じ語が出てくる 3,528 本を、道具の名前を Object から消す前と後で読み比べた。読み方が変わったのは6本。
2本は読めるようになり、4本は読めたまま AST が変わった。`run` と `classify` を直した後は、この2本がどちらも読める。

## 期待する出力が CRuby と違うテスト

数え直しで「不一致」になった8本のうち、6本は、意味論の出力が CRuby 4.0.4 と同じで、テストの期待する出力のほうが CRuby と違う。
`coverage.rb` の `SPEC_DIFF` に理由を書いた。

| テスト | 違い |
| --- | --- |
| io_buffer_set_value_inline.rb、io_buffer_write_answers.rb | IO::Buffer の誤った使い方で、先に調べるものと例外 |
| minmax_comparison_order.rb、minmax_static_literal_order.rb | 比べられない2つを例外の文に書く順 |
| nested_table_boxed_by_reference.rb | 型をつけた配列に別の種類の値を入れると TypeError |
| string_clamp_operand_identity.rb | 凍結の指定がないファイルの文字列のリテラルが凍結されている |

`source_file.rb` は、`__FILE__` の値が違っていた。Spinel の Makefile は `test/source_file.rb` と渡すので、`coverage.rb` も同じ名前で読む。

## 64ビットに収まらない Float の種

残りの `random_float_seed.rb` は、意味論の誤りだった。Spinel モードで `Random.new(1e300)` が RangeError になるが、Spinel は、この書き方では例外にしない。

Spinel は、種の型がコンパイルのときに Float と決まっていれば種を作り、メソッドの引数のように決まっていなければ RangeError にする。型の決まり方は
意味論にないので、Spinel モードでは対象外で止める。CRuby モードは、いままでどおり大きい整数の種にする。

## 前の数え直しから減ったテスト

前の数え直し（c6897875）と、2026-12-25 の途中の結果で一致していて、いまは一致しないテストは5本。違う値になったものはない。

| テスト | いま |
| --- | --- |
| builtins_find.rb | `a.find(&:even?)` が対象外（passing a Proc with & to Array#find） |
| local_named_sb_shim_collision.rb | Spinel モードだけ、`sub!` のブロックが受け手を書き換えると見なして対象外 |
| srange_step_enum_size.rb | 変数に入れた文字列の範囲の `%` が対象外 |
| to_enum_stored_map_select.rb | 変数に入れた `to_enum(:collect)` の `each` が対象外（`Stored__sr_v#each&` がない） |
| poly_slice_bang_recv_root.rb | 5,000 回の `slice!` が 20 秒で終わらない |

はじめの4本は、書き方1つだけを取り出すと読めて一致する。どれもここでは直していない。
