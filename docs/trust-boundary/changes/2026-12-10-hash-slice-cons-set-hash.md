# Hash の each_slice・each_cons の外のブロックが Hash#[]= で別の Hash に書く形

docs/decisions/2026-12-10-hash-slice-cons-set-hash.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceConsSetHash.hash_slice_heads_call`** | `g = {}; h.each_slice(k) { \|w\| g[w[0][0]] = w.length }; g` は新しい Hash を返し、その組は、区切りごとに最初の組のキーから区切りの長さへの対応を前から `hashInsert` で書いたもの（`sliceHeads`）、既定値は nil（`tests/programs/hash_slice_cons_set_hash.rb`）。外は `hash_each_slice_stopsET`（書き換えてよい番地は `g` の Hash だけ） |
| **`Specs.HashSliceConsSetHash.hash_cons_tails_call`** | `h.each_cons(k) { \|w\| g[w[0][0]] = w[-1][1] }` は、窓ごとに最初の組のキーから最後の組の値への対応を書いた Hash を返す（`consTails`）。外は `hash_each_cons_stopsET` |
| `Specs.HashSliceConsSetHash.foldl_hashInsert_fresh` | 整数のキー `f j` がどれも違えば、`hashInsert` を前から重ねた組の列は、組を順に並べたものと同じ |
| `Specs.HashSliceConsSetHash.hash_slice_heads_call_fresh`・`hash_cons_tails_call_fresh` | 上の2つの系: 区切り・窓の最初のキーがどれも違えば、`g` の組は対応を順に並べたもの |
| `Specs.HashSliceConsSetHash.HeapUpd.hashGet'`・`hashGet_set_self'`・`slice_pos`・`assocR_kv'` | 仕様の証明のための小さな補題（`HeapUpd` で書き換えない番地の Hash は変わらない、など） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_set_hash.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
