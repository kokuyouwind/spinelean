# 段階116: `with_index` の Enumerator を、同じ Enumerator の `next` を呼ぶブロックで回す

docs/decisions/2026-12-06-wi-self-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`wi_chunkStopsE`** | `with_index(off)` の Enumerator の `%each_pack` は、元の Enumerator の `%each_pack` が値 `R0 i` を順に渡す（`ChunkStopsE`）なら、`i` 番目に組 `[x, off + i]` を渡す。ブロックは Enumerator 自身を書き換えてよく、`break` か例外で抜けてよい（`WiSelfLemmas.lean`） |
| **`arr_wi_chunkStopsE`** | 元が配列の `each` の Enumerator の場合（組は `[xs[i], off + i]`。`WiSelfLemmas.lean`） |
| **`scaled_next_call`** | `e = xs.each.with_index(o); e.map { \|x, i\| x * e.next[1] }` は `xs[i] * (o + i)` の新しい配列（`Specs/WiSelfNext.lean`、`tests/programs/wi_self_next.rb`） |

## 主張の変更

変えていない（凍結した主張も、既存の補題の主張も）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/wi_self_next.rb`（`with_index` の Enumerator の `map`・`select`・`each` の中で
同じ Enumerator の `next` を呼ぶ形。最後の `next` が StopIteration で抜ける形を含む）で CRuby・Spinel・意味論の出力が一致する。
