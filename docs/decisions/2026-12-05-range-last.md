# 段階100: Range#last(n)・Array#first(n)・last(n) と Integer の Range の first(n) の一般の補題（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階99 の「次にやること」から選んだ。凍結した主張は変えていない。

## `Range#last(n)`

CRuby 4.0.4 の `range_last`（range.c）を写した。

- 終わりが nil なら（引数のあるなしによらず）RangeError「cannot get the last element of endless range」
- 引数なしなら終わりそのもの（端を含まない `1...4` でも 4。繰り返さない）
- 終わりが Integer で始まりが Integer か nil なら `rb_int_range_last`: 端を含まなければ終わりを1つ減らし、始まりが終わりより
  大きければ、`n` を調べる前に空の配列を返す（`(5..1).last(-1)` は `[]`）。`n` が負なら ArgumentError「negative array size」。
  始まりがあれば `n` を長さまでに縮め、`終わり - n + 1` から終わりまでを集める（始まりのない `(..5).last(3)` は `[3, 4, 5]`）
- ほかは `rb_ary_last(rb_Array(range))`、つまり `to_a` の `last(n)`。`1..2.5` は `[1, 2]` から、始まりが Float か nil で終わりが
  Integer でない Range は `to_a` が TypeError

意味論は Range 専用の本体 `rangeLastM`（と `rangeIntLastE`）を `builtinEnumTable` に置き、`last` を（引数のあるなしによらず）その本体に
渡す（段階99 の `first` と同じ形）。これまで `evalSend`・`frangeSend` にあった引数なしの `last` の場合は消した。

意味論の対象外にしたもの:

- Integer でない `n`（CRuby は `NUM2LONG` で Float を切り捨てて使う）と long に収まらない `n`（CRuby は RangeError）
- 縮めたあとで `2^24` 以上の `n`（CRuby は先に `n` 個ぶんの場所を取る。始まりのない Range では縮めない）

長さを縮める比べ方は `始まり > 終わり - n` にした（CRuby は長さ `終わり - 始まり + 1` を先に作る）。結果は同じで、Spinel モードで
大きい Range の長さが int64 からあふれない。int64 の端のすぐ近く（終わりから `n` を引くとあふれるところ）では、Spinel モードの
意味論は RangeError、Spinel は C の符号つきの計算のあふれになる。

## `Array#first(n)`・`last(n)`

`to_a` の `last(n)` に要るので、CRuby 4.0.4 の `ary_take_first_or_last_n` を写して足した（`aryFirstLastN`）。負なら ArgumentError、
長さより大きければ全体の写し。long に収まらない `n` は対象外。`arraySendO` の場合分けに足すと、配列のメソッドを開く既存の証明
（`TallyGroupLemmas` など）が heartbeats の上限に当たったので、場合分けの最後の catch-all から呼ぶ `arraySendMore` に置いた。

## 補題

`lean/SpinelSem/RangeLastLemmas.lean`:

- `range_first_call`: `(a..b).first(n)` は Range の値の列 `rangeVals a b x` の先頭の `n` 個の新しい配列
- `range_last_call`: `(a..b).last(n)` は `rangeVals a b x` の末尾の `n` 個の新しい配列。Spinel モードでは終わり（端を含まなければ
  1つ手前）とそこから `n` を引いた値が int64 に収まること
- `beginless_last_call`: `(..b).last(n)` は終わりまでの `n` 個の新しい配列
- 本体の部分ごとの補題 `rangeLastCollect_run`（最後の while）・`rangeIntLast_run`・`rangeIntLast_nil_run` に分けた。`rangeLastCollectE` を
  別の定義にしたのはこのため（動きは変わらない）

`lean/SpinelSem/Specs/RangeLastSpec.lean`（`tests/programs/range_last_spec.rb`）: `tail_call`・`head_call`・`upto_last_call`。

## Spinel との違い

`tests/programs/range_last.rb` と `range_last_spec.rb` は CRuby・Spinel・意味論で一致する。1件を下書きにした（束 T29、提出しない）:

- `reports/2026-12-05-range-last-arg-order.md`: Spinel の `last(n)` は負の `n` を先に ArgumentError にするので、空の Range の
  `(5..1).last(-1)`（CRuby は `[]`）と終わりのない Range の `(1..).last(-1)`（CRuby は RangeError）が違う（回帰
  `spinel_bug_range_last_arg_order.rb`）
