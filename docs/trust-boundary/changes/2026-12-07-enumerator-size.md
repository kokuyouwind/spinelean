# 段階123: ArithmeticSequence でない Enumerator の `size`

docs/decisions/2026-12-07-enumerator-size.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_size_plain`** | ArithmeticSequence でない Enumerator の `size` は、本体 `enumrPlainSizeE` を self だけの環境で評価した値（`EnumrSizeLemmas.lean`） |
| **`enumr_size_arr`** | 配列が受け手の `each`・`map`・`select` などの Enumerator の `size` は、呼んだ時点の配列の長さ |
| **`enumr_slice_size_arr`**・**`enumr_cons_size_arr`** | `each_slice(n)` は `(L + (n - 1)).fdiv n`、`each_cons(n)` は `max (L + (1 - n)) 0`（Spinel モードでは途中の値が int64 に収まる前提） |
| **`enumr_times_size`**・**`enumr_nil_size`** | `n.times` は `max n 0`、chunk・chunk_while・slice_when・String の Range の `step` は nil |
| `enumr_size_arr_body`・`enumr_slice_size_arr_body`・`enumr_cons_size_arr_body`・`enumr_times_size_body`・`enumr_nil_size_body`・`enumrPlainSizeE_eq`・`pickM_enumrSizeBodies` ほか | 本体の `case` の枝ごとの評価 |
| `arr_size_arg_enumr`・`arr_each_slice_enumr`・`arr_each_cons_enumr`・`builtinEnumTarget_arrEachSlice`・`builtinEnumTarget_arrEachCons` | ブロックなしの `xs.each_slice(n)`・`xs.each_cons(n)`（`0 < n < 2^62`）が作る Enumerator |
| **`Specs.EnumeratorSizeSpec.grown_size_call`** | `e = xs.map; xs.push(x); e.size` は `xs.length + 1`（`tests/programs/enumerator_size_spec.rb`） |
| **`Specs.EnumeratorSizeSpec.slices_call`**・**`windows_call`** | `xs.each_slice(n).size` は `(L + n - 1) / n`、`xs.each_cons(n).size` は `max (L + 1 - n) 0`（`L`・`n` が `2^61` 未満） |

## 主張の変更

凍結した主張は変えていない。`builtinEnumTarget_enumrSize`（`AseqSizeLemmas.lean`、`Enumerator#size` の本体を言う補題）の右辺を、
本体の新しい名前 `enumrSizeE` にした（`Enumerator#size` の本体そのものを変えたため。ArithmeticSequence の `size` の補題
`enumr_aseq_size` の主張は変えていない）。

## 意味論の範囲

- `Enumerator#size` を、ArithmeticSequence でない Enumerator でも定めた（それまでは段階81 から意味論の対象外）。覚えたメソッドの
  名前で、受け手の数（Array・Hash の要素の数、Range の `range_size`、Enumerator の `size`）、`each_slice`・`each_cons` の式、
  `times`・`upto`・`downto` の式、`each_char` の文字の数、Range の `reverse_each` の `range_reverse_size`、大きさの関数を持たないものの nil
  に分ける（`enumrSizeE`・`enumrPlainSizeE`）。受け手の数は `size` を呼んだ時点で読む
- 対象外: `upto`・`downto` の端が Integer でない形、Enumerator を受け手にした Enumerable の本体のブロックなしの呼び出し、
  Integer の Range の `size` そのもの
- テストプログラム: `enumerator_size.rb`（CRuby・Spinel・意味論で一致）、`enumerator_size_more.rb`（`spinel-refuses`）、
  `enumerator_size_spec.rb`・`spinel_bug_enumerator_size_snapshot.rb`（`reports/2026-12-07-enumerator-size-snapshot.md`、T19）、
  `spinel_bug_endless_range_enumerator.rb`（`reports/2026-12-07-endless-range-enumerator.md`、T29）
