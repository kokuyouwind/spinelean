# 下書き: chunk_while・slice_when のブロックの条件つきの `next v` の値が使われない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階48（2026-12-03）で `chunk_while`・`slice_when` を意味論に入れるとき、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_chunk_while_next.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T17。

---

## A conditional `next value` in a `chunk_while` / `slice_when` block is ignored

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p [5, 4, 6, 7].chunk_while { |a, b| next false if b == 7; a < b }.to_a
# CRuby:  [[5], [4, 6], [7]]
# Spinel: [[5], [4, 6, 7]]

p [5, 4, 6, 7].chunk_while { |a, b| next false if b == 7; true }.to_a
# CRuby:  [[5, 4, 6], [7]]
# Spinel: [[5, 4, 6, 7]]

p [5, 4, 6, 7].slice_when { |a, b| next true if b == 7; a > b }.to_a
# CRuby:  [[5], [4, 6], [7]]
# Spinel: [[5], [4, 6, 7]]
```

The result looks as if the `next` were skipped and the block went on to its last expression. An unconditional
`next false` and the same condition written as `b == 7 ? false : a < b` both match CRuby, and a conditional `next` in
`map`, `select`, `sort_by` or `group_by` also matches CRuby, so this seems specific to the `chunk_while` / `slice_when` block.

Expected: the block's value is the `next` value, as in CRuby.
