# Integer の Range の min(n)・max(n)、ブロックつきの min・max・each_entry

docs/decisions/2026-12-13-range-minmax-n.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **Specs/RangeMinmaxN.lean** | tests/programs/range_minmax_n.rb の全体の出力と、引数のある `min`・`max` が Range の本体を呼ぶこと（`dispatch_range_minmax_n`） |

## 主張の変更

凍結した定理の主張は変えていない。`dispatchO` の Range の場合に `rangeNArg`（引数のある `min`・`max`）を足したので、Range の
組み込みのメソッドの呼び出しを開く補題 `dispatch_range`・`dispatch_of_noObj` に前提 `rangeNArg f vs = false`（既定で `by decide`）を
足した。引数のない `min`・`max` とほかの名前では成り立つので、これまでの使い方はそのまま通る。`DenoteProof.lean` の `dispatchO` の
場合分けにも同じ条件を足した（証明だけ）。`rangeNArg` は `@[simp]` にして、`dispatch` を開く既存の `simp` がそのまま通るようにした。
TallyGroupLemmas.lean の `arr_group_by_eql_call` は、Range の本体の表に3つ足したあと既定の heartbeats を越えたので、
`set_option maxHeartbeats 400000 in` をつけた（証明は同じ）。

## 意味論の範囲

Integer の Range のブロックなしの `min(n)`・`max(n)`、Range のブロックつきの `min`・`max`・`each_entry`。
テストプログラム tests/programs/range_minmax_n.rb（定理の対象）と、Spinel との差の回帰 range_minmax_block_spinel_bugs.rb・
array_minmax_break_spinel_bugs.rb・range_each_entry_break_spinel_bugs.rb、ランダムな差分テスト harness/range_more_check.rb（make check の range-more-check）に混ぜた形。

## 信頼する基盤

`harness/ast.rb` の `RANGE_ENUM_METHODS` に `each_entry` を足した。
