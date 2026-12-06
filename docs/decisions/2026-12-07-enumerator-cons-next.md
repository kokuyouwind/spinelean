# 段階127: Enumerator を受け手にした each_cons の一般の仕様と next の証明、ビルドの警告の掃除（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階126 の次の候補のうち
「`each_cons` の `next` の一般の補題」と「main にたまった警告の掃除」を選んだ。意味論は変えていない。凍結した主張も変えていない。

## `each_cons` の一般の仕様（`EnumrConsNextLemmas.lean`）

段階126 で意味論に入れた `n.times.each_cons(m).next` などは差分テストで確かめただけで、証明は `each_slice` だけだった。
`each_cons(n)` の本体（Enumerable の `each_cons` の `each` を `%each_pack` にした形）は、値を1つ受けるたびに次を行う。

1. 窓 `%r` が `n` 個なら、先頭を落とした写しを `%w` に作り（`enumCopyE %w %r 1`）、`%r` をそれにする
2. 値を `%r` に足す
3. `%r` が `n` 個になったら、写しを `%w` に作り（`enumCopyE %w %r 0`）、それを `yield` する

証明は `each_slice`（段階126）と同じ組み立てにした。

- `copy_loop`・`copy_run`: 配列の写し `enumCopyE` の `while` を、写す数による帰納法で1つの式にした
- `consShift_run`・`consPush_run`・`consEmit_run`: 上の 1〜3 のそれぞれ
- `consPart ys n i = (ys.take i).drop (i - n)`: `i` 個を受けたあとの組み立てかけの窓（最後の `n` 個）
- `ConsInv`・`cons_blk_step`: `%each_pack` に渡すブロックの不変条件と1回ぶん。渡した窓の数は `i + 1 - n`（自然数の引き算）
- `enumr_each_cons_stopsW`: 受け手の Enumerator の `%each_pack` が値の列 `ys` を順に渡して終わるなら、`each_cons(n)` は窓
  `(ys.drop j).take n` を `ys.length + 1 - n` 個順に渡して終わる
- `enumr_cons_enumr_packStopsW`・`times_cons_next`・`times_cons_next_end`: その Enumerator の `%each_pack` と、`n.times.each_cons(m)` の
  `next`・StopIteration

`each_slice` と違い、`each_cons` は `yield` のあとも同じ窓の配列を読み続ける（次の値で先頭を落とすとき）。そのため利用者のブロックが
窓の配列を書き換えないことが要る。`enumr_each_cons_stopsW` には「呼び出しの後に作った番地はブロックが書き換えない」前提
`hWt : ∀ j, h.length ≤ j → ¬ W j` を置いた。利用者のブロックには写ししか渡らないので、Ruby のプログラムからは窓の配列に届かない。
`next` の証明では `W` は空なので、この前提はいつも成り立つ。

`slice_nextOkNil` は `each_slice`・`each_cons`・`reverse_each` に共通の `chain_nextOkNil` にし、もとの主張はその系として残した。

## 仕様（`tests/programs/enumerator_cons_next_spec.rb`・`Specs/EnumeratorConsNextSpec.lean`）

- `cons_count_call`: `n.times.each_cons(w)` を `loop` と `next` で最後まで回した回数は `n.toNat + 1 - w`
- `first_cons_call`: `w ≤ n` なら `n.times.each_cons(w).next` は `[0, …, w - 1]`

CRuby・Spinel・意味論の出力は一致する。

## ビルドの警告の掃除

main の `lake build` は警告を 105 件出していた（段階124〜126 で増えたもの）。

- 使っていない simp の引数 91 件: ビルドの記録の位置から機械的に消した
- 使っていない仮定: `enumr_each_with_index_endW`・`enumr_each_with_index_yields`・`enumr_each_with_index_errW`・
  `enumr_each_with_index_untilW`・`enumr_wi_each_untilW`・`each_with_index_enumr`・`arr_enum_chunkStopsW`・`getElem_pickEvery` から、
  証明で使っていない仮定（と、それにしか出てこない暗黙の引数）を外した。前提を減らしただけなので主張は強まる。呼ぶ側も直した

これで `lake build` の警告は 0 件になった。

## 対象にしなかったもの

- `reverse_each` の Enumerator を受け手にした `next` の一般の補題（意味論では扱い、差分テストで確かめた）
- 回数が `2^970` を越える Float の `step`
