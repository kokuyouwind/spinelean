# 段階165: break で抜けたあとも、回しているあいだだけ書き換えた番地が戻る約束

docs/decisions/2026-12-09-tmp-write-break-restore.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ChunkStopsETB`** | `ChunkStopsET` に命題 `B` を足した約束。`B` のもとで、ブロックが `break` で抜けるときも `W` だけを書き換えるなら、`break` で止まったときのヒープも `h` から `W` だけを書き換えたもの（`TmpWriteProtocol.lean`） |
| **`chunkStopsET_of_B`**・**`chunkStopsETB_of_ET`** | `B` が偽の `ChunkStopsETB` と `ChunkStopsET` は同じ |
| **`hashIterSet_restore`** | 回しているあいだ `each` の数を1つ増やしていた Hash を戻すと、`h` から `W` だけを書き換えたヒープになる（`HashEwoLemmas.lean`） |
| **`hash_ewo_pack_stopsETB`** | Hash の `each_with_object(g)` の Enumerator の `%each_pack` は、どの `B` についても `ChunkStopsETB`。`hash_ewo_pack_stopsET` はその系 |
| **`enumr_pred_twoTB`** | 値を2つ渡す Enumerator の `any?`・`all?`・`none?` は、`%each_pack` が `ChunkStopsETB B` なら、途中で止まったときのヒープが `B` のもとで `h` から `W0` だけの書き換え（`EnumrTwoPredLemmas.lean`）。`enumr_pred_twoT` はその系 |
| **`Specs.HashEwoAnyRestore.any_then_add_call`** | `any?` が途中で止まったあとの `h[k] = 0` は RuntimeError にならず、Hash は `k` に 0 を足したもの（`tests/programs/hash_ewo_any_restore.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`hash_ewo_pack_stopsET`・`enumr_pred_twoT` は主張をそのままに、新しい `B` つきの補題の
系として証明し直した（一般化。既存の主張は系として従う）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_any_restore.rb`（CRuby・Spinel・意味論が一致する）を足した。
