# Hash の each_slice・each_cons の区切り・窓の中の each が、回している最中の受け手の Hash を読む形

docs/decisions/2026-12-10-hash-slice-cons-lookup-push.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `HashHas` | 番地 `a` が組の列 `es`・既定値 `d` の Hash であること（動いている `each` の数は問わない） |
| `chunkStopsETX_mono_R` | `ChunkStopsETX` の渡す値の関係を弱める |
| **`hash_each_slice_stopsETXH`** | Hash の `each_slice(n) { ... }` は、区切りを渡すときに Hash の組と既定値が変わっていないこと（`HashHas`）も約束する。`hash_each_slice_stopsETX` はその系 |
| **`hash_each_cons_stopsETXH`** | Hash の `each_cons(n) { ... }` の同じ形。`hash_each_cons_stopsETX` はその系 |
| `hash_each_slice_stopsETH`・`hash_each_cons_stopsETH` | 上の2つの `B`・`X` が偽の形（`ChunkStopsET`） |
| `Specs.HashSliceConsLookupPush.lookup_nodup` | キーが重ならない組の列では、`j` 番目のキーで引くと `j` 番目の値 |
| `Specs.HashSliceConsLookupPush.win_lookup_push` | 外のブロックの1回分: 区切り・窓 `w` を `w.each { \|kv\| break kv[0] if h[kv[0]] < 0; r << h[kv[0]] }` で回し、`break` した値（整数）なら `r` に積むと、`r` の配列の後ろに `winPushVK` を積む。内は `elems_each_push_untilN` |
| **`Specs.HashSliceConsLookupPush.hash_slice_lookup_push_call`** | `r = []; h.each_slice(k) { \|w\| x = w.each { \|kv\| break kv[0] if h[kv[0]] < 0; r << h[kv[0]] }; r << x if x.is_a?(Integer) }; r` は、区切りごとに前から値が 0 以上で続く組の値と、次の組（あれば）のキーを積んだ列をつないだ配列を返す（キーが重ならない前提）。外は `hash_each_slice_stopsETH` |
| **`Specs.HashSliceConsLookupPush.hash_cons_lookup_push_call`** | `h.each_cons(k) { \|w\| ... }`（内は同じ）は、窓ごとに積んだ列をつないだ配列を返す。外は `hash_each_cons_stopsETH` |

## 主張の変更

凍結した主張は変えていない。`hash_each_slice_stopsETX`・`hash_each_cons_stopsETX` は主張を変えず、渡す値の関係を強めた
`*_stopsETXH` の系にした（強める変更。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_lookup_push.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
