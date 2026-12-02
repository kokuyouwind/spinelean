# 下書き: chunk のブロックが返す nil・:_separator・:_alone・_ で始まる Symbol を特別に扱わない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階50（2026-12-03）で `chunk` を意味論に入れるとき、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_chunk_keys.rb`・`tests/programs/spinel_bug_chunk_reserved_key.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T18。

---

## `Enumerable#chunk` treats nil, `:_separator`, `:_alone` and other `_`-symbols as ordinary keys

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p [1, 2, 0, 3, 0, 0, 4].chunk { |x| x == 0 ? nil : true }.to_a
# CRuby:  [[true, [1, 2]], [true, [3]], [true, [4]]]
# Spinel: [[true, [1, 2]], [nil, [0]], [true, [3]], [nil, [0, 0]], [true, [4]]]

p [1, 2, 0, 3, 0, 0, 4].chunk { |x| x == 0 ? :_separator : x > 2 }.to_a
# CRuby:  [[false, [1, 2]], [true, [3]], [true, [4]]]
# Spinel: [[false, [1, 2]], [:_separator, [0]], [true, [3]], [:_separator, [0, 0]], [true, [4]]]

p [1, 2, 0, 3, 0, 0, 4].chunk { |x| x == 0 ? :_alone : true }.to_a
# CRuby:  [[true, [1, 2]], [:_alone, [0]], [true, [3]], [:_alone, [0]], [:_alone, [0]], [true, [4]]]
# Spinel: [[true, [1, 2]], [:_alone, [0]], [true, [3]], [:_alone, [0, 0]], [true, [4]]]

p [1, 2].chunk { |x| :_foo }.to_a
# CRuby:  RuntimeError (symbols beginning with an underscore are reserved)
# Spinel: [[:_foo, [1, 2]]]
```

The documented special return values of the `chunk` block (`nil` / `:_separator` drop the element, `:_alone` makes a singleton chunk,
other symbols starting with `_` raise) are not handled; they are grouped like ordinary keys. There is no error, so the result is
silently different. Ordinary keys (true/false, Integer, String) give the same result as CRuby.

Expected: the same result as CRuby.
