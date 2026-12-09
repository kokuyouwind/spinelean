# Hash の each_slice・each_cons の区切り・窓で、内の each が値つきの break で抜け、本体が外の配列に積む形

docs/decisions/2026-12-10-hash-slice-cons-break-push.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.HashSliceConsBreakPush.win_push_kv` | 外のブロックの1回分: 組の配列の区切り・窓 `w` を `w.each { \|kv\| break kv[1] if kv[1] < 0; r << kv[0] }` で回し、`break` した値（整数）なら `r` に積むと、`r` の配列の後ろに `winPushKV` を積む。内は `elems_each_push_untilN` |
| `Specs.HashSliceConsBreakPush.assocR_kv` | 組の配列の関係 `assocR` から、組の番地が `r` の配列と別で、中身が整数の組であることを取り出す |
| **`Specs.HashSliceConsBreakPush.hash_slice_break_push_call`** | `r = []; h.each_slice(k) { \|w\| x = w.each { \|kv\| break kv[1] if kv[1] < 0; r << kv[0] }; r << x if x.is_a?(Integer) }; r` は、区切りごとに前から値が 0 以上で続く組のキーと、次の組（あれば）の負の値を積んだ列をつないだ配列を返す（`tests/programs/hash_slice_cons_break_push.rb`）。外は `hash_each_slice_stopsET`（書き換えてよい番地は `r` の配列だけ） |
| **`Specs.HashSliceConsBreakPush.hash_cons_break_push_call`** | `h.each_cons(k) { \|w\| ... }`（内は同じ）は、窓ごとに積んだ列をつないだ配列を返す。外は `hash_each_cons_stopsET` |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_break_push.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
