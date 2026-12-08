# 配列から直接作った `each_cons` の Enumerator を一番内側にする（2026-12-08）

## 背景

配列から直接作った `xs.each_slice(k)` の Enumerator は証明した（docs/decisions/2026-12-08-arr-slice-enumr.md）。
`xs.each_cons(k)` も、Enumerator が覚える受け手は配列になる。ただし `Array#each_cons` は組み込みの繰り返しではなく、Enumerable の
本体（`arrEachConsBody`）が窓を組み立てるブロック `consBlkE` を配列の組み込みの `each` に渡す。Enumerator の `each_cons`
（`enumrEachConsBody`）は同じブロックを `%each_pack` に渡す。

ブロックの1回ぶんの補題 `cons_blk_stepEF` は、ブロックを `yield` で呼ぶ形（`yieldBlkO`。ローカル変数は `frames` の先頭）だけを
言っていた。組み込みの `each` は同じブロックを `blockO`（ローカル変数は `env` のまま）で呼ぶので、そのままでは使えなかった。
また不変条件 `ConsInv` は本体の `self` を Enumerator に決めていた。

## 決めたこと

意味論は変えず、補題を足した。

- `lean/SpinelSem/EnumrConsNextLemmas.lean`: `ConsInvV`（`ConsInv` の `self` を任意の値にしたもの。`ConsInv J ys n a` は
  `ConsInvV J ys n (.ref "Enumerator" a)` と定義の上で同じ）と、`cons_blk_runEF`（`cons_blk_stepEF` の中身を、ブロックの本体
  `consBlkE` を走らせた結果について言う形に分けたもの）。`cons_blk_stepEF` は `cons_blk_runEF` から出す形に証明し直した
  （主張は変えていない）
- `lean/SpinelSem/ArrConsEnumrLemmas.lean`:
  - `cons_blk_stepB`: `blockO` で呼ぶ形。ローカル変数を `frames` の先頭に積んだ状態で `ConsInvV` を言えば、`cons_blk_runEF` が使える
  - `arr_each_cons_stopsGEF`: 配列の `each_cons(n) { ... }` は窓の新しい配列を順に渡す（`ChunkStopsE`）。組み込みの `each` の
    `each_arr_stops` に `cons_blk_stepB` を渡す
  - `arr_cons_enumr_chunkStopsE`: 配列の `each_cons(n)` の Enumerator の `%each_pack`（`chunkStopsE_layer`）
  - `arr_cons_wi_reverse_each_stopsE`: その `with_index(o)` の Enumerator の `reverse_each { ... }`（`wi_reverse_each_stopsELR`）

仕様の例は `tests/programs/arr_cons_enumr.rb` と `Specs/ArrConsEnumr.lean` の `arr_cons_wi_rev_call`。
`xs.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w.length }` は、Range 版の
`range_cons_wi_rev_call` と同じ `k * min S (S + 1 - m).toNat`（`S = L + 1 - k` は窓の数）を返す。

## Spinel との差

固定した版の Spinel は、`Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る（これまでと同じ）。
`tests/programs/arr_cons_enumr.rb` に `# spinel-refuses:` の印をつけた。CRuby と意味論は一致する。

## 次の候補

- Range から直接作った `(a..b).each_slice(k)`・`each_cons(k)` の Enumerator（Range の `each_slice` も Enumerable の本体なので、
  `cons_blk_runEF` と同じ分け方が要る）
- `each_with_index.reject` の版
