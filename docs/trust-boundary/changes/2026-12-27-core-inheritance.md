# 組み込みのクラスの継承の残りを読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-core-inheritance.md](../../decisions/2026-12-27-core-inheritance.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録の表の形に広がった。

## 信頼する基盤

読む前の書き換えに `RescueValuePass`・`CoreEvalPass`・`ErrorAllocatePass` を足し、`ErrorPass`・`CorePass`・`LiteralSendPass`・`SameFormPass` の範囲を広げた。
信頼するのは次の判定。

- `rescue k` が、先の節が合わなかったときに `k === e` を書いた順に1度ずつ調べ、クラスとモジュールのほかの値では TypeError を起こすこと
- 例外の `dup`・`exception(m)` が、インスタンス変数を全部写し、`initialize` を呼ばないこと。写す変数の一覧（`ErrorMakers#kept_names`）は文面から集める
- `raise K, m` が `K.exception(m)` を呼び、組み込みの `exception` が `new` を通らずに `initialize` を呼ぶこと
- Array・Hash・String の値の変換では、継承したクラスの `to_ary`・`to_hash`・`to_str` が呼ばれないこと
- `instance_eval` のブロックの中で、受け手を書いても呼ばれるメソッドが変わらないと言う判定（`CoreEvalPass#own`）

確かめているのは `harness/core_inheritance_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`。
