# 一番内側を Range や `n.times` にした `with_index(o)` の Enumerator を `reverse_each` で包んで回す形

docs/decisions/2026-12-08-range-wi-reverse-each.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `not_win` | 呼ぶときのヒープの中の番地は、`reverse_each` が書き換えてよい番地（`W` と `%r` の番地 `L`）に入らない（`WiRevEachLemmas.lean`、private） |
| **`wi_reverse_each_stopsE`** | `with_index(o)` の Enumerator を `reverse_each { ... }` で回す一般形。中の Enumerator の `%each_pack` が値の列 `ys` を渡すなら、`i` 回目に組 `[ys[n - 1 - i], o + (n - 1 - i)]` を渡し、ブロックは成功して進むか `break` か例外で抜けてよい |
| `arr_wi_reverse_each_stopsE` | 主張は変えず、上の系として証明し直した |
| **`range_wi_reverse_each_stopsE`**・**`times_wi_reverse_each_stopsE`** | 一番内側が Range の `each`・`n.times` の場合 |
| **`Specs.RangeWiRevEach.range_wi_rev_call`** | `(lo..up).each.with_index(1).reverse_each { \|x, i\| break if x < m; t += x * i }` のメソッドは、`m` 以上の要素に位置を掛けた和を返し、出力を変えない |
| **`Specs.RangeWiRevEach.times_wi_rev_call`** | `n.times.with_index(1).reverse_each { \|x, i\| break if x < m; t += x + i }` のメソッドは、`m` 以上の要素に位置を足した和を返し、出力を変えない |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない（`arr_wi_reverse_each_stopsE` は証明だけを一般形の系に直した）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/range_wi_rev_each.rb` を足した（CRuby と意味論の出力が一致する。
Spinel はコンパイル時に断る）。
