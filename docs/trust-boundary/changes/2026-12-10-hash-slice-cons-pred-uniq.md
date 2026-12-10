# Hash の each_slice・each_cons の Enumerator の any?・uniq の仕様の例

docs/decisions/2026-12-10-hash-slice-cons-pred-uniq.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceConsPredUniq.slice_any_raise_add_call`** | `h.each_slice(n).any? { \|s\| raise IndexError if s[0][1] < 0; s[0][1] > k }` を `rescue` で囲んだあと `h[k] = 0` を足すメソッドは、区切りの最初の組の値で決まる `headAnyVal` を返し、Hash は `k` に 0 を足したものになる（`tests/programs/hash_slice_cons_pred_uniq.rb`）。`enumr_pred_TX` に `hash_slice_enumr_chunkStopsETX` を重ねる |
| **`Specs.HashSliceConsPredUniq.cons_uniq_break_add_call`** | `h.each_cons(n).uniq { \|w\| break nil if w[0][1] < 0; w[0][0] > k }` のあと `h[k] = 0` を足すメソッドは、窓の最初の組の値に負のものがあれば nil、なければ長さが `uniqByL` と同じ配列を返し、Hash は `k` に 0 を足したものになる。`enumr_uniq_TX` に `hash_cons_enumr_chunkStopsETX` を重ねる |
| `Specs.HashSliceConsPredUniq.headAnyVal_of_none`・`headAnyVal_of_some` | `headAnyVal` を `List.range` の `find?` から読む |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_pred_uniq.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
