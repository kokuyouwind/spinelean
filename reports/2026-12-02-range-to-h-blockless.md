# 下書き: ブロックなしの Range#to_h が NoMethodError

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階46（2026-12-02）で、組み込みの Range の Enumerable のメソッドを意味論に入れるとき、CRuby と Spinel で比べた。
> テスト: `tests/programs/builtin_enum_range_to_h.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T12。

---

## `Range#to_h` without a block is missing

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
begin
  p (1..3).to_h
rescue TypeError => e
  puts e.message
end
# CRuby:  wrong element type Integer (expected array)
# Spinel: undefined method 'to_h' for an instance of Range (NoMethodError)
```

With a block, `(1..3).to_h { |x| [x, x * 2] }` works in Spinel. Without a block CRuby uses `Enumerable#to_h`, which raises
`TypeError` for the Integer elements (and works for a Range whose elements are pairs is not possible, so this is only about the
error). This is minor; reporting it as a question may be enough.

Expected: `TypeError` as in CRuby (or the same `to_h` as with a block).
