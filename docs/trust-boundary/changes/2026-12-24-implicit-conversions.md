# 例外クラスの本体・ふつうのクラスの `to_ary`・`==` の定義し直しを読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-implicit-conversions.md](../../decisions/2026-12-24-implicit-conversions.md)。

## 補題と定理

`lean/SpinelSem/Specs/WithdrawShortage.lean`（`tests/programs/withdraw_shortage.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `withdraw_ok`: 残高が足りれば、`withdraw(b, a)` は `b - a` を返し、状態を変えない。
- `withdraw_shortage`: 足りなければ、クラスが `Shortage`、メッセージが `"short by #{a - b}"`、`@lack` が `a - b` の例外で止まる。
- `need_spec`: 例外を捕まえて `e.lack` を返す `need(b, a)` は、`max(a - b, 0)` を返す。
- `own_eq`: 定理で使うメソッド表は、意味論がクラスの定義を実行したときに作るものと同じ。
- `program_output`: ファイル全体の出力。

どれも、Spinel モードでは引き算が int64 に収まることを前提にする。定理が述べているのは、書き換えた後のクラスと関数について。
もとの `class Shortage < StandardError` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、本体のある例外クラス、`to_ary` を定義したクラス、組み込みのクラスの `==` の定義し直しに広がった。

## 信頼する基盤

`harness/source_rewrite_errors.rb`・`harness/source_rewrite_to_ary.rb` と、`harness/source_rewrite_implicit.rb` の `==` の部分が、
Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- 例外の中身を、意味論の例外の値が cause を置くところに置くこと。`harness/ast.rb` の `error_body` が、書き換えの作る
  `instance_variable_set(:@__sr_error, …)` と `instance_variable_get(:@__sr_error)` だけをそう読む
- `raise` が cause を決める決まりを、文面に書き出したもの
- 組み込みが `to_ary` を呼ぶところの一覧（`ARGUMENTS`・`ELEMENTS`・`HIDDEN`）に抜けがないこと
- 数の `==` が右辺の `==` を呼ぶ条件と、配列などの `==` が要素の `==` を呼ぶときに対象外で止めること
