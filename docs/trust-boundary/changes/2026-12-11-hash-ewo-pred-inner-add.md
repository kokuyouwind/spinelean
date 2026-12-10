# all?・none? のブロックが受け手の Hash に新しいキーを足そうとする形

docs/decisions/2026-12-11-hash-ewo-pred-inner-add.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hash_ewo_pack_stopsETXI`** | Hash の `each_with_object(g)` の Enumerator の `%each_pack` が、値を渡すときに Hash の組と既定値が変わっておらず、動いている `each` の数が 0 でないこと（`HashIterAt … True`）を約束する形（HashEwoLemmas）。`hash_ewo_pack_stopsETXH` はその系 |
| **`Specs.HashEwoPredInnerAdd.all_inner_add_call`** | `h.each_with_object(t).all? { \|kv, m\| h[m] = 1 if kv[1] < 0; kv[1] <= m }` を `rescue RuntimeError` で囲んだあとの `h[t] = 0` は通り、値は `innerAddVal`（負の組で RuntimeError なら nil）。前提はどのキーも `t` でないこと |
| **`Specs.HashEwoPredInnerAdd.none_inner_add_call`** | 同じ形の `none?`（ブロックの値は `kv[1] > m`） |
| `Specs.HashEwoPredInnerAdd.hashLookup_intPairs_none` | キーがどれも `t` でない整数の組の列に、キー `t` はない |

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない（`hash_ewo_pack_stopsETXH` は強めた `hash_ewo_pack_stopsETXI` の系として同じ主張で残した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_pred_inner_add.rb` を足した。CRuby と意味論は一致し、Spinel は
回している最中のキーの追加を例外にしない既知の差（reports/2026-12-01-hash-map-add-key.md）で出力が違う。

## 信頼する基盤

変更なし。
