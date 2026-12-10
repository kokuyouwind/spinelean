# Hash の each_slice・each_cons の内の each が受け手の Hash を読んで別の Hash に書く形

docs/decisions/2026-12-10-hash-slice-cons-inner-lookup.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceConsInnerLookup.hash_slice_inner_lookup_call`** | `g = {}; h.each_slice(k) { \|w\| w.each { \|kv\| break if kv[1] < 0; g[kv[0]] = h[kv[1]] } }; g` は新しい Hash を返し、その組は、区切りごとに前から値が 0 以上で続く組のキーから、組の値で受け手の Hash を引いた値（キーになければ既定値）への対応を前から書いたもの（`sliceLook`）、既定値は nil（`tests/programs/hash_slice_cons_inner_lookup.rb`）。外は `hash_each_slice_stopsETH` |
| **`Specs.HashSliceConsInnerLookup.hash_cons_inner_lookup_call`** | `h.each_cons(k)` で、窓ごとに前から値が 0 以上で続く組の値から `h[値]` への対応を書いた Hash を返す（`consLook`）。外は `hash_each_cons_stopsETH` |
| `Specs.HashSliceConsInnerLookup.win_set_look`・`h_get_kv1`・`look`・`sliceLook`・`consLook` | 区切り・窓の1回分（値の式が受け手の Hash を読んでよい形、内は `elems_each_hset_untilN`）と、`h[kv[1]]`、仕様の組の列 |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_inner_lookup.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
