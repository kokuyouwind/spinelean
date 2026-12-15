# Range の cycle、slice_before・slice_after

docs/decisions/2026-12-15-range-cycle-slice.md

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

Range のブロックつきの `cycle`・`cycle(n)` と、ブロックなしの `cycle`（`cycle` を覚えた Enumerator。`enumrKinds` の最後に足した）。
Enumerable の本体（`enumSliceWhenMethods`。Array・Range・Hash・Enumerator・Set・include Enumerable のクラス）に `%slice_before`・
`%slice_after`（パターンかブロック）。対象外: Integer でも nil でもない `cycle` の n、`slice_before(nil)`。
テストプログラム tests/programs/range_cycle_slice.rb、ランダムな差分テスト harness/range_more_check.rb（make check の range-more-check）に
`cycle`・`slice_before`・`slice_after` を混ぜた。

## 信頼する基盤

`harness/ast.rb`: `x.slice_before(pat).to_a`・`x.slice_before { }.to_a`（`slice_after` も）を `x.%slice_before(pat)`・
`x.%slice_before { }` に読む（`SLICE_PAT`・`slice_when_to_a?`・`slice_when_call`）。`RANGE_ENUM_METHODS` と `BLOCK_SENDS_WITH_ARGS` に
`cycle` を足した。
