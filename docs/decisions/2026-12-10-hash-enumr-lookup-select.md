# Hash の Enumerator の select・count のブロックから受け手の Hash を読む仕様（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-has-enumr.md で、Hash の `each`・`each_with_object`・`each_slice`・`each_cons` の Enumerator の
`%each_pack` が、値を渡すときに受け手の Hash の組と既定値が変わっていないこと（`HashHas`）も約束する形（`*_ETXH`）にした。
仕様の例は `map` のブロックだけだったので、次の候補に「`select`・`count` など `map` 以外のメソッドのブロックでも受け手の Hash を読む
仕様」を挙げていた。

## 決めたこと

意味論は変えていない。`*_ETXH` の約束は `ChunkStopsETX` の形なので、`map` と同じく
`enumr_select_stopsETX`（値を1つ渡す Enumerator にも使える）と `enumr_count_twoTX`（値を2つ渡す Enumerator）にそのまま重ねられる。
値を1つ渡す Enumerator の `count` の `ChunkStopsETX` 版はなかったので、`enumr_count_twoTX` から値を分ける段を外した写し
`enumr_count_TX`（EnumrOneCountLemmas.lean）を足した。

仕様の例は `tests/programs/hash_enumr_lookup_select.rb` の3つ。

- `each_select_lookup(h)`: `h.each.select { |kv| h[kv[0]] > 0 }` は、引いた値が正の組の配列 `[k, v]` を集めた配列
- `slice_count_lookup(h, n)`: `h.each_slice(n).count { |s| h[s[0][0]] > 0 }` は、最初の組の値が正の区切りの数
- `ewo_count_lookup(h, o)`: `h.each_with_object(o).count { |kv, m| h[kv[0]] > m }` は、値が `o` より大きい組の数

キーは整数で重ならない前提（`lookup_nodup` を使う）は段階178・179 と同じ。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 外のブロックの書き換えを `Hash#[]=` などにした形（別の Hash に書く）
- `any?`・`all?`・`uniq` の値を1つ渡す Enumerator の `ChunkStopsETX` 版
