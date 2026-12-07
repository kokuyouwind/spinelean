# 一番内側を Range や `n.times` にした `with_index(o)` の Enumerator を `reverse_each` で包んで回す形（2026-12-08）

## 背景

`xs.each.with_index(1).reverse_each { ... }` の仕様は `arr_wi_reverse_each_stopsE` で書けるようになった
（docs/decisions/2026-12-08-wi-reverse-each.md）。その次の候補が、一番内側を Range の `each` や `n.times` にした形
（`(lo..up).each.with_index(1).reverse_each { ... }`・`n.times.with_index(1).reverse_each { ... }`）だった。

`arr_wi_reverse_each_stopsE` の証明は、一番内側の `%each_pack`（配列なら `arr_enum_chunkStopsE`）を `wi_chunkStopsE` に渡し、
`reverse_each` の一般形 `enumr_reverse_each_stopsGH` につなぐ組み立てで、一番内側が配列であることを使うのは最初の1か所だけだった。

## 決めたこと

`WiRevEachLemmas.lean` の組み立てを、一番内側を前提として受ける一般形に分けた。

- `wi_reverse_each_stopsE`: `with_index(o)` の Enumerator（番地 `a`）が覚えている Enumerator（番地 `b`）の `%each_pack` が、
  `reverse_each` が書き換える番地の書き換えのあとのどのヒープからでも値の列 `ys` を順に渡す（`ChunkStopsE`。`b` の前提 `Pb` は
  ヒープだけで決まり、その書き換えで崩れない）なら、`a` の `reverse_each { ... }` は `i` 回目に組 `[ys[n - 1 - i], o + (n - 1 - i)]`
  を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい
- `arr_wi_reverse_each_stopsE`: 主張は変えず、上の系として証明し直した
- `range_wi_reverse_each_stopsE`: 一番内側が Range の `each` の場合（`range_enum_chunkStopsE` を渡す）
- `times_wi_reverse_each_stopsE`: 一番内側が `n.times` の場合（`times_chunkStopsE` を渡す）

仕様の例として `tests/programs/range_wi_rev_each.rb` と `Specs/RangeWiRevEach.lean` を足した。

- `range_wi_rev_call`: `(lo..up).each.with_index(1).reverse_each { |x, i| break if x < m; t += x * i }` は、`m` 以上の要素に
  1 から数えた位置を掛けた和を返す（後ろから `min L (lo + L - m).toNat` 個。`L` は Range の要素の数）
- `times_wi_rev_call`: `n.times.with_index(1).reverse_each { |x, i| break if x < m; t += x + i }` は、`m` 以上の要素に位置を
  足した和を返す（後ろから `min L (L - m).toNat` 個。`L = n.toNat`）

意味論は変えていない。

## Spinel との差

固定した版の Spinel は、配列のときと同じく `Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る
（`unsupported call ... reverse_each`）。`tests/programs/range_wi_rev_each.rb` に `# spinel-refuses:` の印をつけた。
CRuby と意味論は一致する。

## 次の候補

- `ewi_pack_stopsE` を使って、ブロックなしの `each_with_index` の Enumerator を `map`・`select` など `%each_pack` を回すメソッドで
  包む形を、ブロックが例外で抜けてよい形に広げる
- 一番内側を `reverse_each` や `each_slice` の Enumerator にした `with_index(o).reverse_each`（`wi_reverse_each_stopsE` に
  その `ChunkStopsE` を渡す）
