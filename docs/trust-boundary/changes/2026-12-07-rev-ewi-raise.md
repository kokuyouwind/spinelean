# 段階137: `reverse_each` の重ねを例外で抜けてよい形に広げ、`each_with_index` の例外の仕様を書く

docs/decisions/2026-12-07-rev-ewi-raise.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_reverse_each_stopsGE`** | Enumerator の `reverse_each { ... }` の一般形の、利用者のブロックが成功して進むか、`break` か例外で抜けてよい形（`ChunkStopsE`）。`enumr_reverse_each_stopsG` はその系に書き直した（`EnumrRevNextLemmas.lean`） |
| **`revSrc_chunkStopsE`**・**`revChainS_chunkStopsE`** | 一番内側（`n.times`・Range・配列の `each`）の Enumerator と、それを `reverse_each` で `m` 段包んだ Enumerator の `%each_pack` の、例外で抜けてよい形。`revSrc_packStopsW`・`revChainS_chunkStopsL` はその系に書き直した（`EnumrRevSrcLemmas.lean`） |
| **`revChainS_each_with_index_stopsE`** | 重ねた Enumerator の `each_with_index { \|x, i\| ... }` の、例外で抜けてよい形。`revChainS_each_with_index_stopsW` はその系に書き直した（`EwiStopsLemmas.lean`） |
| **`revSrc_each_with_index_stopsE`** | 包まない `n.times`・Range・配列の `each` の Enumerator の `each_with_index { ... }` の、例外で抜けてよい形 |
| `chunkStopsE_fwdH`・`chunkStopsE_layerH`・`chunkStopsE_weakenR` | 受け渡しの段の、ヒープについての前提を中へ渡す `ChunkStopsE` 版と、値の関係を弱める補題。`chunkStopsE_fwd`・`chunkStopsE_layer` は前者の系に書き直した（`YieldProtocol.lean`） |
| **`Specs.RevEwiRaise.rev_ewi_raise_call`** | `(lo..hi).each.reverse_each.each_with_index { \|x, i\| raise IndexError if i >= m; t += x * i }` を `rescue IndexError` で囲んだメソッドは、Range を後ろから並べた列の先頭 `min L m.toNat` 個に添字を掛けた和を返す（`tests/programs/rev_ewi_raise.rb`） |
| **`Specs.RevEwiRaise.times_ewi_raise_call`** | `n.times.each_with_index { ... }` の同じ形のメソッドは `Σ_{i < min n m} i * i` を返す |

## 主張の変更

凍結した主張は変えていない。既存の補題の主張も変えていない（`enumr_reverse_each_stopsG`・`revSrc_packStopsW`・`revChainS_chunkStopsL`・
`revChainS_each_with_index_stopsW`・`chunkStopsE_fwd`・`chunkStopsE_layer` は、強めた新しい補題の系として証明だけを書き直した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/rev_ewi_raise.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
