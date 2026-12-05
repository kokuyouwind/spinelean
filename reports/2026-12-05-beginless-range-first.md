# 下書き: 始まりのない Range の `first(n)` が RangeError にならず、int64 の最小値から数えた配列を返す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階99（2026-12-05）で、端のない Range を意味論に入れて CRuby と Spinel を比べた。
> テスト: `tests/programs/spinel_bug_beginless_range_first.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T29。

---

## `first(n)` on a beginless Range returns values instead of raising RangeError

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
begin
  p (..3).first(1)
rescue RangeError => e
  puts "RangeError: #{e.message}"
end
# CRuby:  RangeError: cannot get the first element of beginless range
# Spinel: [-9223372036854775808]
```

CRuby's `range_first` raises RangeError for a beginless Range, with or without an argument. Spinel raises it for
`(..3).first` and `(..3).min`, but `first(1)` seems to start counting from the int64 minimum. The result is silently
wrong instead of an error.
