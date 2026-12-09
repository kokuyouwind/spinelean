# 段階171: 値を1つ渡す Enumerator の map を、回しているあいだだけ書き換える番地が戻る形に広げる

docs/decisions/2026-12-09-map-one-etx.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_map_stopsE_TX`** | 値を1つ渡す Enumerator（`ValsOther`）の `map` の一般の仕様。`%each_pack` は回しているあいだだけ番地 `T` を書き換えてよく（`ChunkStopsETX B X`）、利用者のブロックは `break`・例外で抜けてよい。`B`・`X` のもとでは止まったときのヒープも `W0` と結果の配列だけの書き換え（`MapExcLemmas.lean`） |
| **`Specs.HashSliceMapRestore.slice_map_raise_add_call`** | Hash の `each_slice(n)` の Enumerator の `map` のブロックを `raise` で抜けて `rescue` したあとの `h[k] = 0` は RuntimeError にならない。抜けなければ結果は区切りの最初の組の値の配列（`tests/programs/hash_slice_map_restore.rb`） |
| **`Specs.HashSliceMapRestore.cons_map_break_add_call`** | 同じく `each_cons(n)` の Enumerator の `map` のブロックを `break` で抜けたあと。抜けなければ結果は窓の最初の組のキーの配列 |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`enumr_map_stopsE` は主張を変えずに `enumr_map_stopsE_TX` の系として証明し直した。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_map_restore.rb`（CRuby・Spinel・意味論が一致する）を足した。
