# 下書き: 終わりが Float の無限大の Range の `size`・`count` が Infinity でなく Integer になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階99（2026-12-05）で、`1..2.5` のブロックなしの `size`・`count` と端のない Range を意味論に入れて CRuby と
> Spinel を比べた。
> テスト: `tests/programs/spinel_bug_range_size_infinity.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T29。

---

## `Range#size` and `Range#count` return an Integer instead of Infinity when the end is Float::INFINITY

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
inf = 1.0 / 0
p (1..inf).size
p (1..inf).count
p (1..).size
# CRuby:  Infinity
#         Infinity
#         Infinity
# Spinel: -9223372036854775807
#         9223372036854775807
#         Infinity
```

CRuby computes the size with `ruby_float_step_size`, which gives Infinity for an infinite end, and `count` without
arguments returns the size when the Range starts with an Integer. Spinel already answers Infinity for the endless Range
`1..`. In another program the first line printed `9223372036854775807` instead, so the value seems to depend on the
surrounding code.
