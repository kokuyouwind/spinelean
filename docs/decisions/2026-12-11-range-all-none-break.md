# Range の Enumerator の all?・none? を利用者の break で抜ける例（2026-12-11）

## 背景

配列の `each_with_index`・`each.with_index(off)` の Enumerator の `all?`・`none?` を利用者の `break` で抜ける例は
docs/decisions/2026-12-11-all-none-break.md で証明した。次の候補に、同じ形の Range 版を残していた。

## 決めたこと

意味論は変えていない。補題を1つ足し、仕様の例 `tests/programs/range_all_none_break.rb` を足した。

- `range_wi_chunkStopsE`（RangeWiChunkLemmas.lean）: Range の `each` の Enumerator の `with_index(off)` の Enumerator の
  `%each_pack` が `i` 番目に組 `[lo + i, off + i]` を渡す（`ChunkStopsE`）。`arr_wi_chunkStopsE` の Range 版で、
  `wi_chunkStopsE` に `range_enum_chunkStopsE` を重ねるだけ
- `range_ewi_all_ne(lo, hi, t, u)`: `(lo..hi).each_with_index.all? { |x, i| break i if x > t; x != u }`。
  `range_ewi_pack_stopsE` を `B`・`X` が偽の `ChunkStopsETX` にして `enumr_pred_twoTXB` に重ねる（`range_ewi_all_ne_call`）
- `range_wi_none_eq(lo, hi, t, u)`: `(lo..hi).each.with_index(1).none? { |x, i| break nil if i > t; x == u }`。
  `range_wi_chunkStopsE` を同じように重ねる（`range_wi_none_eq_call`。番号が整数のモードに収まることを前提にする）
- 値は配列版と同じ `firstStopVal`（Specs/EnumrAllNoneBreak）で書く。Range の要素は `lo + j` なので、配列版の `xs.getD j 0` が
  `lo + j` に変わるだけ

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。なお、Spinel はブロックが `break` だけで真偽値を返さない
`(1...1).each_with_index.all? { |x, i| break 1 }` をコンパイル時に断る（`unsupported condition (non-bool)`）。
ブロックの値が真偽値でない `all?` は Spinel の型推論の制限なので、バグの下書きにはしていない。

## 次の候補

- Hash の `each_with_object(k)` の `all?`・`none?` で `k` がもう Hash のキーになっている形（回している途中で値を書き換える）
- Range の `each_slice`・`each_cons` の Enumerator の `all?`・`none?` の `break`
