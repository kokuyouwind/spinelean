# `new` に多すぎる引数を渡したときの、キーワードの数え方（2026-12-26）

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`String.new(*xs, capacity: 3)`・`Hash.new(*xs, capacity: 3)` に多すぎる引数を渡したときの ArgumentError の文で、キーワードを given に
数えていた。CRuby は、キーワードを受け取る `new`（Hash・String・Regexp）では数えず、受け取らない `new`（Array・Object・Set）では
1つの Hash として数える。

## 信頼する基盤

`harness/source_rewrite_splat.rb` が、キーワードを受け取るクラスを `NEW_KEYWORDS` で見分ける。`tests/programs/new_splat_keyword_count.rb` と、
Spinel のテスト `string_new_eval_order.rb` の書き換えの前後（`harness/source_rewrite_check.rb`）で確かめた。
