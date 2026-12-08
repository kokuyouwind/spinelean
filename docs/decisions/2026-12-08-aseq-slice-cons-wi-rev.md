# ArithmeticSequence を一番内側にした `each_slice`・`each_cons` の `with_index(o).reverse_each`（2026-12-08）

## 背景

`with_index(o).reverse_each` の一番内側は、配列・Range・`n.times`（`reverse_each` の重ねを含む）と、配列・Range から直接作った
`each_slice`・`each_cons` まで証明した（docs/decisions/2026-12-08-range-slice-cons-enumr.md）。次の候補だった Hash から直接作った
`each_slice`・`each_cons` を調べたところ、今の約束の形（`ChunkStopsE`）にはそのまま乗らないことがわかった。

- Hash の繰り返し（`%each_assoc`）は、回しているあいだ Hash 自身の「動いている `each` の数」（`hashIterSet`）を書き換える。
  `ChunkStopsE` は、ブロックを呼ぶときのヒープが呼び出しの前のヒープから `W` の番地だけを書き換えたものであること（`HeapUpd W`）と、
  ブロックの不変条件 `J` が変数の差し替えとヒープの末尾への追加だけで保たれることを前提にしている。Hash の番地は呼び出しより前に
  あり、`reverse_each` の補題の不変条件は「ヒープは呼んだときのヒープの末尾に足したもの」なので、数の書き換えで崩れる
- Hash が渡す組 `[k, v]` は、毎回ヒープの末尾に新しく作る配列で、番地が前もって決まらない。`each_slice`・`each_cons` の補題は、
  渡す値の列 `ys` が前もって決まっている形（`seqR ys`）を前提にしている

Hash を扱うには、約束の形に「回しているあいだだけ書き換え、終わると戻す番地」と「値をヒープの関係で言う中の約束」を足す段階が要る。
そこで今回は、もう約束の形が揃っている ArithmeticSequence（ブロックなしの `step` が作る Enumerator）を一番内側にした。

## 決めたこと

意味論は変えず、補題を足した（`lean/SpinelSem/AseqSliceConsWiRevLemmas.lean`）。

- `aseq_enum_chunkStopsE_upd`: `aseq_enum_chunkStopsE` の、呼ぶときの状態の前提 `AseqRecv` を、呼び出しの前のヒープで言った形。
  呼ぶときのヒープは書き換えてよい番地 `W` だけが変わっているので、Enumerator を書き換えなければ `AseqRecv` は崩れない
- `aseq_each_slice_stopsEW`・`aseq_each_cons_stopsEW`: ArithmeticSequence の Enumerator の `each_slice(n) { ... }`・
  `each_cons(n) { ... }`。`enumr_each_slice_stopsGEF`・`enumr_each_cons_stopsGEF` に、中の約束として上を渡すだけ。ブロックは
  Enumerator と内部の配列のほかの番地を書き換えてよい
- `aseq_slice_wi_reverse_each_stopsE`・`aseq_cons_wi_reverse_each_stopsE`: その `with_index(o)` の Enumerator を `reverse_each` で
  回す。`wi_reverse_each_stopsELR` に渡す（`revChainS_slice_wi_reverse_each_stopsE` と同じ組み立て）

仕様の例は `tests/programs/aseq_slice_cons_wi_rev.rb` と `Specs/AseqSliceConsWiRev.lean`。

- `aseq_slice_wi_rev_call`: `lo.step(up, sp).each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }`
  を `rescue IndexError` で囲んだメソッドは `L - min L ((m - 1).toNat * k)`（`L` は `stepVals lo up false sp` の長さ）を返す
- `aseq_cons_wi_rev_call`: `lo.step(up, sp).each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w.length }` は
  `k * min S (S + 1 - m).toNat`（`S = L + 1 - k`）を返す

どちらも Range の版（`Specs/RangeSliceConsEnumr.lean`）の写しで、Range の要素の列 `rangeVals` を `stepVals` にしたもの。

## Spinel との差

固定した版の Spinel は、`Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る（これまでと同じ）。
`tests/programs/aseq_slice_cons_wi_rev.rb` に `# spinel-refuses:` の印をつけた。CRuby と意味論は一致する。

## 次の候補

- Hash を約束の形に入れる（回しているあいだだけ書き換える番地と、値をヒープの関係で言う中の約束）。そのあとで Hash から直接作った
  `each_slice`・`each_cons`、Hash の `each_with_index` などの Enumerator
- `each_with_index.reject` の版（並行して each_with_index の値の渡し方を直しているので、それが入ってから）
