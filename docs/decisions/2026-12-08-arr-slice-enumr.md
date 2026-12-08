# 配列から直接作った `each_slice` の Enumerator を一番内側にする（2026-12-08）

## 背景

`xs.each.each_slice(k).with_index(1).reverse_each { ... }` は証明した（docs/decisions/2026-12-08-slice-wi-rev-src.md）。
ふつうの Ruby では `xs.each` をはさまずに `xs.each_slice(k)` と書く。こう書くと、`each_slice(k)` の Enumerator が覚える受け手は
Enumerator でなく配列になる。その `%each_pack` は、配列の組み込みの `each_slice`（`eachSliceO`）に、受けた値をそのまま `yield`
するブロックをつけて呼ぶ。これまでの補題（`enumr_slice_enumr_chunkStopsE` など）は受け手が Enumerator の場合だけで、この形に入らなかった。

## 決めたこと

意味論は変えず、補題を足した（`lean/SpinelSem/ArrSliceEnumrLemmas.lean`）。

- `blockLoop_slice_stops`・`each_slice_stops`: 組み込みの `Array#each_slice` の、ブロックが `break` か例外で抜けてよい形。
  これまでの `blockLoop_slice_inv`・`each_slice_inv` はブロックがいつも成功する形だけだった
- `arr_slice_enumr_chunkStopsE`: 配列の `each_slice(n)` の Enumerator の `%each_pack` は、配列を `n` 個ずつに区切った新しい配列
  （番地は呼び出しの前のヒープより後ろ）を順に渡す（`ChunkStopsE`）。`enum_chunkStopsE`（配列などの `each` の Enumerator）と
  同じ形で評価器を開く。違うのは `case` で選ぶ枝（`each_slice` は 10 番目）と、渡す値が呼び出しのたびに作る配列であること
- `arr_slice_wi_reverse_each_stopsE`: その `with_index(o)` の Enumerator を `reverse_each { ... }` で回す。
  `wi_reverse_each_stopsELR` に上の `%each_pack` を渡す（`revChainS_slice_wi_reverse_each_stopsE` と同じ組み立て）

仕様の例は `tests/programs/arr_slice_enumr.rb` と `Specs/ArrSliceEnumr.lean` の `arr_slice_wi_rev_call`。
`xs.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }` を `rescue IndexError` で
囲んだメソッドは、`xs.each` をはさむ版と同じ `L - min L ((m - 1).toNat * k)` を返す。

`RevSrc` に配列の `each_slice` を足す案はとらなかった。`RevSrc` は「値の列を渡す Enumerator」を表し、`reverse_each` の重ね・
`next`・`each_slice`・`each_cons` などの補題がその場合分けを持つ。区切りは呼び出しのたびに新しい配列なので値の列では言えず、
場合を足すとそれらの補題すべてに手が入る。

## Spinel との差

固定した版の Spinel は、`Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る（これまでと同じ）。
`tests/programs/arr_slice_enumr.rb` に `# spinel-refuses:` の印をつけた。CRuby と意味論は一致する。

## 次の候補

- 配列から直接作った `each_cons(k)` の Enumerator（`Array#each_cons` は組み込みの繰り返しでなく、Enumerable の本体を `each` で回すので、
  別の補題が要る）
- `each_with_index.reject` の版
