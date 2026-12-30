# 値を2つ渡す Enumerator の `count(&b)` と、同じ名前の定数の探し方を直す（2026-12-31）

決定の記録は [docs/decisions/2026-12-31-two-value-count-and-nested-names.md](../../decisions/2026-12-31-two-value-count-and-nested-names.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

読む前の文面の書き換え（`harness/`）の判定を4つ直した。どれも main で違う値になっていた。

- `source_rewrite_splat.rb`: 値を2つ渡す Enumerator がありうるファイルでは、`count(&b)` などを `{ |x| b.call(x) }` にしない
- `source_rewrite_class_variables.rb` と、それを継ぐ `const_missing`・`value_constants`・`missing_constants`・`changed_constants`:
  `C::V` の `C` を、文面で囲むクラスとモジュールの順に探す。継承や include で先に見つかりうるときはやめる
- `source_rewrite_cursors.rb`・`library_sources/range_values.rb`: 回すだけで例外になる Enumerator を組み込みのものとみなす。端が数でない Range の
  `each.size`・`reverse_each.size` が例外になる形は、対象外で止める
- `source_rewrite_error_fields.rb`・`source_rewrite_threads.rb`: 利用者の値が書き換えの印かを見るとき、利用者の `==`・`<=>` を呼ばない

確かめているのは `harness/block_delivery_check.rb`・`harness/namespace_check.rb`・`harness/rewrite_found.rb`。
