# Hash の Enumerator の select・count のブロックから受け手の Hash を読む仕様

docs/decisions/2026-12-10-hash-enumr-lookup-select.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_count_TX`** | 値を1つ渡す Enumerator（`ValsOther`）の `count { ... }` の一般の仕様。`%each_pack` が `ChunkStopsETX` の形なら、ブロックが値を返せば truthy の数を数え、`break`・例外で抜ければ同じく止まる。`enumr_count_twoTX` から値を分ける段を外した写し |
| `Specs.HashEnumrLookupSelect.intPairs_nodup`・`intPairs_lookup`・`assocR_int` | 整数の組の列の Hash で、キーが重ならなければ `i` 番目のキーで引くとその組の値になること、`assocR` の値の中身 |
| **`Specs.HashEnumrLookupSelect.each_select_lookup_call`** | `h.each.select { \|kv\| h[kv[0]] > 0 }` は、値が正の組の配列 `[k, v]` を集めた新しい配列を返す（キーが重ならない前提）。Hash と出力は変えない |
| **`Specs.HashEnumrLookupSelect.slice_count_lookup_call`** | `h.each_slice(n).count { \|s\| h[s[0][0]] > 0 }` は、最初の組の値が正の区切りの数（`slicePos`）を返す |
| **`Specs.HashEnumrLookupSelect.ewo_count_lookup_call`** | `h.each_with_object(o).count { \|kv, m\| h[kv[0]] > m }` は、値が `o` より大きい組の数を返す |

## 主張の変更

凍結した主張も、既存の補題の主張も変えていない（新しい補題と仕様を足しただけ）。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_enumr_lookup_select.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
