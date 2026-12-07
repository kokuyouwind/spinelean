# 段階129: reverse_each の Enumerator を包んだ Enumerator の next（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階128 の次の候補のうち
「`reverse_each` の Enumerator を包んだ Enumerator の `next`（`n.times.reverse_each.each_slice(2)` など）」を選んだ。
もう1つの候補（回数が `2^970` を越える Float の `step`）は後に回した。意味論は変えていない。凍結した主張も変えていない。

## 段階128 の補題をそのまま重ねられなかった理由

Enumerator の `reverse_each` は、受け手の値を集めた配列 `%r` を呼び出しの時点のヒープの末尾に作り、利用者のブロックを
呼ぶあいだもその配列を読み続ける。段階128 の `enumr_reverse_each_stopsW` は、ブロックが書き換えてよい番地 `W` が
「呼び出しの前のヒープより後ろ」を含まないこと（`hWt`）を前提にしていた。

ところが `each_slice` などの包む側の補題（`enumr_each_slice_stopsW`）は、中の `%each_pack` に「呼び出しの前のヒープより後ろは
どこでも書き換えてよい」（`W j ∨ h.length ≤ j`）という約束を求める。包む側は自分の作業用の配列（組み立てかけの区切り）を
書き換えるからで、その配列は `reverse_each` を呼ぶ前にも、ブロックを呼んだあとにも作られる。この約束のままでは、
`%r` が書き換えられないことを言えない。

## 呼び出しの時点のヒープの長さで分ける

`%r` の番地は「`reverse_each` を呼んだ時点のヒープの長さ `L`」で決まる。そこで、呼び出しの状態についての前提をとる
`ChunkStopsW` の `P` に `s.heap.length = L` を置き、書き換えてよい番地から `L` だけを除く形にした。

- `enumr_reverse_each_stopsL`（`EnumrRevNextLemmas.lean`）: ヒープの長さが `L` の状態から呼び、ブロックが番地 `L` を書き換えなければ、
  値の列を後ろから渡す。値を渡すときのヒープは `L` より長い（値の関係に `L < H.length` を足した）。
  段階128 の `enumr_reverse_each_stopsW` はこの系にした（主張は同じ）
- `enumr_each_slice_stopsG`（`EnumrSliceNextLemmas.lean`）: `each_slice` の一般形。中の `%each_pack` の約束を長さ `L` ごとに受け取り、
  中のブロックが書き換えてよい番地 `Win L` と値の関係 `Rin L` を引数にした。段階126 の `enumr_each_slice_stopsW` は
  `Win L j = W j ∨ h.length ≤ j` の場合の系にした（主張は同じ）
- `enumr_each_slice_stopsL`: `Win L j = W j ∨ (h.length ≤ j ∧ j ≠ L)` の場合。`each_slice` は最初の区切りの配列を番地 `L - 1` に作り、
  後の区切りの配列はブロックを呼んだ時点のヒープ（`L` より長い）より後ろに作るので、番地 `L` は書き換えない
- 補題の部品 `SliceInv`・`slice_blk_step` は、組み立てかけの配列の番地が入る範囲 `Wq` を引数にした（段階126 では `h.length ≤ q` に固定）
- `chunkStopsW_fwdH`・`chunkStopsW_layerH`（`EnumrRevChainLemmas.lean`）: 受け渡しの段で、ヒープについての前提を中の呼び出しへ渡す
- `enumr_rev_enumr_chunkStopsL`: `reverse_each` の Enumerator の `%each_pack` の、長さ `L` ごとの形

## `next`

- `restartable_enumr`: 受け手が Enumerator なら `%restartable` は受け手のそれを返す
- `times_rev_slice_next`・`times_rev_slice_next_end`: `n.times.reverse_each.each_slice(m)` の `next` は `i` 番目に
  `(timesVals n).reverse` の `i` 番目の区切りの新しい配列を返し、最後まで回ったら StopIteration

Spinel のモードの前提は、`reverse_each` が `%j` を長さから減らすので `n.toNat < 2^63 - 1`（段階128 と同じ）。

## 仕様（`tests/programs/enumerator_rev_chain_next_spec.rb`・`Specs/EnumeratorRevChainNextSpec.lean`）

- `rev_slice_count_call`: `n.times.reverse_each.each_slice(w)` を `loop` と `next` で最後まで回した回数は `sliceLen n.toNat w`
- `first_rev_slice_call`: `0 < n` なら最初の組は `n - 1` から 0 までの先頭 `w` 個（`(timesVals n).reverse.take w`）

CRuby・Spinel・意味論の出力は一致する。

## 対象にしなかったもの

- `each_cons` で `reverse_each` を包む形（`n.times.reverse_each.each_cons(2)`）。`each_cons` も `each_slice` と同じ形に一般化すれば届く
- `reverse_each` を `reverse_each` で包む形
- 回数が `2^970` を越える Float の `step`
