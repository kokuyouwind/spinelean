# 配列の each_slice で満ちていない最後の区切りが受け手を伸ばす補題と仕様（2026-12-10）

## 背景

docs/decisions/2026-12-10-array-slice-grow.md で、組み込みの `Array#each_slice` を CRuby の `Enumerable#each_slice` に合わせ、区切りの
大きさを呼んだ時点の長さで抑え（`sliceCap`）、満ちていない最後の区切りのブロックのあとは回さない（`sliceBlk` が `.brk recv` で終える）
ようにした。補題 `sliceLoop_grow`・`eachSliceO_grow` は満ちた区切りだけが続く形で、最後の区切りが受け手を伸ばす形は言えなかった。

## 決めたこと

- `sliceLoop_growL`・`eachSliceO_growL`（`ArrSliceGrowLemmas`）: `N` 回の満ちた区切りのあと、いまの配列が `N * k` 個以下で `P` が成り立つか、
  `N * k` 個より多く `N * k + k` 個より少なく、満ちていない最後の区切りを受け取ったブロックが成功して `P` を成り立たせる、という形。
  最後の区切りのブロックが配列を伸ばしても、そこで終わって受け手を返す。
- 既存の `sliceLoop_grow`・`eachSliceO_grow` は `P := I N` の系として証明し直した（主張は変えない）。
- 仕様の例 `tests/programs/array_slice_pad_last.rb` の `pad_last(xs, k)`。`xs.each_slice(k) { |s| c += 1; xs << 0 if s.length < k }` のあと
  `c` を返す。`Specs.ArraySlicePadLast.pad_last_call`: 要素が `k` 個以上（`0 < k ≤ L`）なら、区切りの数 `sliceLen L k` を返し、配列は `L` が
  `k` で割り切れればそのまま、割り切れなければ 0 を1つ足したもの（`padZ`）。
- 要素が `k` 個より少ない配列は、区切りの大きさが長さに抑えられ、唯一の区切りが `each` の途中で渡る。長さは `k` より短いので 0 を足し、
  足した 0 がもう一度、満ちていない最後の区切りとして渡る（`[7, 8]` と `k = 3` で区切り2つ、`[7, 8, 0, 0]`）。テストプログラムで見るだけにした。

## Spinel との差

Spinel は区切りの大きさを抑えないので、要素が `k` 個より少ない例で区切り1つ・`[7, 8, 0]` になる。既に下書きのある
`reports/2026-12-10-array-slice-grow.md`（束 T10）と同じ原因なので、下書きは足さずテストに `# spinel-bug:` を付けた。

## 次の候補

- 要素が `k` 個より少ない配列で、抑えた大きさの区切りが受け手を伸ばし、その続きが最後の区切りになる形の仕様（`sliceCap` が長さを返す場合の `eachSliceO_growL`）
