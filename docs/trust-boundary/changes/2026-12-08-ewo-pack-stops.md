# each_with_object の Enumerator の %each_pack を例外で抜けてよい形で示す

docs/decisions/2026-12-08-ewo-pack-stops.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ewo_pack_stopsE`** | `each_with_object(g)` の Enumerator の `%each_pack` の一般の仕様（`ChunkStopsE`）。受け手の `each_with_object(g)` が `i` 回目に `ys[i]` を読むなら、`i` 番目に新しい組の配列 `[ys[i], g]`（`ewoR`）を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい（`EwoPackStopsLemmas.lean`） |
| `arr_ewo_pack_stopsE`・`range_ewo_pack_stopsE` | 受け手が配列・Range の場合 |
| `arr_each_with_object_enumr`・`range_each_with_object_enumr` | ブロックなしの `xs.each_with_object(g)`・`(lo..up).each_with_object(g)` がヒープの末尾に Enumerator を作る |
| `blockLoop_seq_stopsI`・`ewiBlk_pre2`・`ewoR_mono` | 読む値が不変条件に頼ってよい繰り返し、組を作るブロックの1回（2つ目の値は任意）、`ewoR` がヒープの伸びで崩れない |
| `Specs.EwoTwoApply.ewo_count_over_call`・`ewo_any_eq_call`・`range_ewo_count_call`・`ewo_div_call` | tests/programs/ewo_two_apply.rb の4つのメソッドの仕様（配列の each_with_object の Enumerator の count・any?・ZeroDivisionError で抜ける map、Range の count） |

## 主張の変更

変えていない（新しい補題だけ）。

## 意味論の範囲

変えていない。テストプログラム `ewo_two_apply.rb` を足した。

## 信頼する基盤

変えていない。
