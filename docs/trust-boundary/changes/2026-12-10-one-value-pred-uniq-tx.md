# 値を1つ渡す Enumerator の any?・all?・none?・uniq の ChunkStopsETX 版

docs/decisions/2026-12-10-one-value-pred-uniq-tx.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_pred_TX`** | 値を1つ渡す Enumerator（`ValsOther`）の `any?`・`all?`・`none?` の一般の仕様。`%each_pack` が `ChunkStopsETX` の形なら、最後まで回れば `b0`、途中で止まれば `!b0`、例外で抜ければ同じ例外で止まる。止まったときのヒープは `B`・`X` のもとで `W0` だけの書き換え。`enumr_pred_twoTX` から値を分ける段を外した写し |
| **`enumr_uniq_TX`** | 値を1つ渡す Enumerator の `uniq { ... }` の一般の仕様（`ChunkStopsETX` 版）。結果は `(uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst` の新しい配列、`break`・例外で抜ければ同じく止まる。`enumr_uniq_twoTX` の写し |
| `enumr_uniq_one` | 主張は変えず、証明を `enumr_uniq_TX` の系にした（`T`・`B`・`X` が空。`chunkStopsETX_of_B`・`chunkStopsETB_of_ET`・`chunkStopsET_of_E`）。EnumrOneUniqLemmas.lean から EnumrOnePredUniqLemmas.lean へ移した |
| **`Specs.HashEachPredUniqRaise.any_raise_add_call`** | `h.each.any? { \|kv\| raise IndexError if kv[1] < 0; kv[1] > k }` を `rescue` したあと `h[k] = 0` を足しても RuntimeError にならず、値は `anyRaiseVal` |
| **`Specs.HashEachPredUniqRaise.uniq_raise_add_call`** | `h.each.uniq { \|kv\| raise IndexError if kv[1] < 0; kv[0] > k }` も同じく、負の値があれば nil、なければ長さが `uniqByL` と同じ配列 |

## 主張の変更

凍結した主張も、既存の補題の主張も変えていない（`enumr_uniq_one` は証明の書き直しと定義する場所の移動だけ）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_each_pred_uniq_raise.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
