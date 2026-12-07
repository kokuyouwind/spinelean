# 段階130: reverse_each の Enumerator を each_cons で包んだ Enumerator の next（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階129 の次の候補のうち推奨順の1つめ
「`each_cons` で `reverse_each` を包む形（`n.times.reverse_each.each_cons(2)`）」を選んだ。意味論は変えていない。
凍結した主張も変えていない。

## each_cons を each_slice と同じ一般形にする

段階129 で、`reverse_each` の Enumerator が呼び出しの時点のヒープの末尾（番地 `L`）に作る作業用の配列 `%r` を守るため、
`each_slice` の補題を「中の `%each_pack` の約束を呼び出しの時点のヒープの長さ `L` ごとに受け取る形」（`enumr_each_slice_stopsG`）にした。
`each_cons` も中の `%each_pack` に「呼び出しより後ろの番地はどこでも書き換えてよい」約束を求めていたので、同じ形にした。

- `ConsInv`・`cons_blk_step`（段階127 の部品）: 窓の配列の番地が入る範囲 `Wq` と、中のブロックが書き換えてよい番地 `Wi` を引数にした。
  `each_cons` は窓の配列を、ブロックを呼んだ時点のヒープの末尾に作る（`hfresh`）。窓の配列は次の値を受け取るときにも読むので、
  利用者のブロックが書き換えないこと（`hWt`。呼び出しの後に作った番地を書き換えない）は段階127 のまま使う
- `enumr_each_cons_stopsG`（`EnumrConsNextLemmas.lean`）: `each_cons` の一般形。段階127 の `enumr_each_cons_stopsW` はこの系にした（主張は同じ）
- `enumr_each_cons_stopsL`・`enumr_cons_enumr_packStopsL`: 中のブロックに番地 `L` だけを書き換えさせない場合と、その Enumerator の `%each_pack`

## `next`

- `times_rev_cons_next`・`times_rev_cons_next_end`（`EnumrRevConsLemmas.lean`）: `n.times.reverse_each.each_cons(m)` の `next` は `i` 番目に
  `(timesVals n).reverse` の `i` 番目からの `m` 個の新しい配列を返し、最後まで回ったら StopIteration

Spinel のモードの前提は、`reverse_each` が `%j` を長さから減らすので `n.toNat < 2^63 - 1`（段階128・129 と同じ）。

## 仕様（`tests/programs/enumerator_rev_cons_next_spec.rb`・`Specs/EnumeratorRevConsNextSpec.lean`）

- `rev_cons_count_call`: `n.times.reverse_each.each_cons(w)` を `loop` と `next` で最後まで回した回数は `n.toNat + 1 - w`
- `first_rev_cons_call`: `w ≤ n` なら最初の窓は `n - 1` から 0 までの先頭 `w` 個（`(timesVals n).reverse.take w`）

CRuby・Spinel・意味論の出力は一致する。

## 対象にしなかったもの

- `reverse_each` を `reverse_each` で包む形（内側の `reverse_each` の `%r` と外側の `%r` の両方を守る形が要る）
- 回数が `2^970` を越える Float の `step`
