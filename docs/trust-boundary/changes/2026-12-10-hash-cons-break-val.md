# each_cons の窓で、内の each の break が値を持ち、抜ける条件が一般の式の形

docs/decisions/2026-12-10-hash-cons-break-val.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`pairs_each_add_untilG`** | `ps.each { \|kv\| break w if cond; t += ge }` の形。`pairs_each_add_until` の足す部分 `kv[sel]` を、`u0` 番目より前の組で状態を変えずに整数 `f (a + t)` を返す一般の式 `ge` にした（`HashSliceConsDirectLemmas.lean`） |
| **`Specs.HashConsBreakVal.hash_cons_break_neg_call`** | `h.each_cons(k) { \|w\| x = w.each { \|kv\| break kv[1] if kv[1] < 0; t += kv[0] }; t += x if x.is_a?(Integer) }` は、窓ごとに、前から値が 0 以上で続く組のキーと、次の組（あれば）の値を足したものの和を返す（`tests/programs/hash_cons_break_val.rb`）。内は `pairs_each_add_until`、外は `hash_each_cons_stopsET` をそのまま使う |
| **`Specs.HashConsBreakVal.hash_cons_break_prod_call`** | `h.each_cons(k) { \|w\| x = w.each { \|kv\| break kv[0] if kv[0] == kv[1]; t += kv[0] * kv[1] }; t += x if x.is_a?(Integer) }` は、窓ごとに、前からキーと値が異なる組が続くあいだの積と、次の組（あれば）のキーを足したものの和を返す。内は `pairs_each_add_untilG` |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`pairs_each_add_until` は主張を変えずに `pairs_each_add_untilG` の系として証明し直した（一般化）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_cons_break_val.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
