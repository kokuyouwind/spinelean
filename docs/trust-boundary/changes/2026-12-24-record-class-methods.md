# Struct のクラスメソッド、オブジェクトへの `def o.f`、トップレベルの `self`、演算子の `undef` を読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-record-class-methods.md](../../decisions/2026-12-24-record-class-methods.md)。

## 補題と定理

`lean/SpinelSem/Specs/TaxPrice.lean`（`tests/programs/tax_price.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `with_tax_call`: `Price.with_tax(n)` は、`yen` が `n`、`tax` が `n / 10`（切り下げ）の Price をヒープの末尾に1つ作って返す。
- `total_call`: `price.total` は2つのメンバーの和を返し、状態を変えない。
- `pay_call`: `pay(n)` は `n + n / 10` を返す。Price を1つ作るほかは、何も変えない。
- `program_output`: ファイル全体の出力。

税と合計が（Spinel モードでは）int64 に収まることを前提にする。
定理が述べているのは、書き換えた後の、モジュール `Price__sr_class` の関数 `with_tax` について。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、Struct・Data のブロックの中の `def self.f`・`class << self` と `P.members`、定数に入れたオブジェクトへの
`def o.f`、トップレベルの `self`、ファイルに書いたクラスでの `==`・`eql?`・`hash`・`to_s`・`inspect`・`<=>` の `undef` に広がった。

## 信頼する基盤

`harness/source_rewrite_record_class.rb`・`harness/source_rewrite_hidden_class.rb`・`harness/source_rewrite_main_self.rb` と、
`harness/source_rewrite_forms.rb`・`harness/source_rewrite_method_table.rb` に足した部分が、Ruby ソースから意味論の AST への変換に加わる。
ここに誤りがあると、元と違うプログラムについての証明になる。

- クラスメソッドの呼び出しが、レシーバの値で正しい行き先に分かれること。レシーバのない呼び出しのうち、クラスがもとから答える名前（`ANSWERED`）の一覧に抜けがないこと
- 足したクラスとモジュールの名前が、プログラムの出力と例外の文面に出ないこと
- `main` に答えられるメソッド（`SAME`）が、ふつうのオブジェクトと同じ答えを返すこと
- 取り消した名前を、組み込みのメソッドが定義の有無を尋ねずに呼ぶこと（`ALWAYS`）
