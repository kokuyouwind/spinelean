# Range から直接作った `each_slice`・`each_cons` の Enumerator を一番内側にする（2026-12-08）

## 背景

配列から直接作った `xs.each_slice(k)`・`xs.each_cons(k)` の Enumerator は証明した（docs/decisions/2026-12-08-arr-slice-enumr.md、
docs/decisions/2026-12-08-arr-cons-enumr.md）。Range では `(lo..up).each.each_cons(k)` のように `each` をはさむ形だけを証明していた
（docs/decisions/2026-12-08-slice-wi-rev-src.md）。ふつうの Ruby は `(lo..up).each_slice(k)` と直接書く。

`Range#each_slice`・`Range#each_cons` は、配列の `each_slice` と違って、どちらも組み込みの繰り返しではなく Enumerable の本体で、
区切りや窓を組み立てるブロックを Range の組み込みの `each` に渡す。`each_cons` のブロックの1回ぶんは段階155 で `blockO` で呼ぶ形
（`cons_blk_stepB`）にしてあった。`each_slice` のブロックの1回ぶん（`slice_blk_stepEQ`）は、ブロックを `yield` で呼ぶ形
（`yieldBlkO`）で、本体の `self` を Enumerator に決めていた。

## 決めたこと

意味論は変えず、補題を足した。

- `lean/SpinelSem/EnumrSliceNextLemmas.lean`: `SliceInvV`（`SliceInv` の `self` を任意の値にしたもの。`SliceInv J ys n a` は
  `SliceInvV J ys n (.ref "Enumerator" a)` と定義の上で同じ）と、`slice_blk_runEQ`（`slice_blk_stepEQ` の中身を、ブロックの本体
  `sliceBlkM` を走らせた結果について言う形に分けたもの）。`slice_blk_stepEQ` は `slice_blk_runEQ` から出す形に証明し直した
  （主張は変えていない）
- `lean/SpinelSem/RangeSliceConsEnumrLemmas.lean`:
  - `each_range_stopsV`: 組み込みの `Range#each` の、渡す値を `(rangeVals lo up x)[i]` で言う形（配列の版と同じ形にして、
    窓や区切りのブロックの補題を値の列 `rangeVals` でそのまま使う）
  - `range_each_cons_enumr`・`range_each_cons_stopsGEF`・`range_cons_enumr_chunkStopsE`・`range_cons_wi_reverse_each_stopsE`:
    `each_cons` の Enumerator を作ること、窓を順に渡すこと、その `%each_pack`、`with_index(o).reverse_each`
  - `slice_blk_stepB`・`range_each_slice_stopsGEF`・`range_slice_enumr_chunkStopsE`・`range_slice_wi_reverse_each_stopsE`:
    `each_slice` の同じ組み立て。`range_each_slice_stopsGEF` は、`each` を回し切ったあとの最後の短い区切りを渡すところまで言う
    （`enumr_each_slice_stopsGEF` と同じ）。Enumerator を作る補題 `range_each_slice_enumr` は前からあった

仕様の例は `tests/programs/range_slice_cons_enumr.rb` と `Specs/RangeSliceConsEnumr.lean`。

- `range_slice_wi_rev_call`: `(lo..up).each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }`
  を `rescue IndexError` で囲んだメソッドは `L - min L ((m - 1).toNat * k)`（`L` は Range の要素の数）を返す
- `range_cons_wi_rev_call`: `(lo..up).each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w.length }` は
  `k * min S (S + 1 - m).toNat`（`S = L + 1 - k`）を返す

どちらも `each` をはさむ版（`Specs/SliceWiRevSrc.lean`）・配列の版と同じ値で、証明はその写し。

## Spinel との差

固定した版の Spinel は、`Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る（これまでと同じ）。
`tests/programs/range_slice_cons_enumr.rb` に `# spinel-refuses:` の印をつけた。CRuby と意味論は一致する。

## 次の候補

- `each_with_index.reject` の版（並行して each_with_index の値の渡し方を直しているので、それが入ってから）
- Hash から直接作った `each_slice`・`each_cons`（Hash も Enumerable の本体を `each` で回す。組を渡すので、渡す値の列が要る）
