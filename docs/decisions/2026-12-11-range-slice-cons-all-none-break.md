# Range の each_slice・each_cons の Enumerator の all?・none? を利用者の break で抜ける例（2026-12-11）

## 背景

Range の `each_with_index`・`each.with_index(off)` の Enumerator の `all?`・`none?` を利用者の `break` で抜ける例は
docs/decisions/2026-12-11-range-all-none-break.md で証明した。次の候補に、同じ形の `each_slice`・`each_cons` 版を残していた。

## 決めたこと

意味論は変えていない。新しい補題のファイルは作らず、仕様の例 `tests/programs/range_slice_cons_all_none_break.rb` を足した。

- `range_slice_all_ne(lo, hi, n, t, u)`: `(lo..hi).each_slice(n).all? { |s| break s[0] if s[0] > t; s[0] != u }`。
  `range_slice_enumr_chunkStopsE` を `B`・`X` が偽の `ChunkStopsETX` にして、値を1つ渡す `enumr_pred_TXB` に重ねる
  （`range_slice_all_ne_call`）
- `range_cons_none_eq(lo, hi, n, t, u)`: `(lo..hi).each_cons(n).none? { |w| break nil if w[0] > t; w[0] == u }`。
  `range_cons_enumr_chunkStopsE` を同じように重ねる（`range_cons_none_eq_call`）
- 値は `firstStopVal`（Specs/EnumrAllNoneBreak）で書く。`j` 番目の区切りの先頭は `sliceHead lo n j`（`lo + j * n`）、`j` 番目の窓の
  先頭は `lo + j`。区切りの先頭は `def` にして、`simp` が `↑(j * n)` を `↑j * ↑n` に開いて `omega` が扱えない積にならないようにした
- 区切り・窓の配列の先頭を読む補題 `arrIndex_sliceAt_range_zero`・`arrIndex_window_range_zero` は仕様のファイルに置いた

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- Hash の `each_with_object(k)` の `all?`・`none?` で `k` がもう Hash のキーになっている形（回している途中で値を書き換える）
- Range の `each_slice`・`each_cons` の Enumerator の `any?`・`find` を利用者の `break` で抜ける形
