# 下書き: 始まりが Float の Range の、ブロックなしの `each` がその場で TypeError になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階97（2026-12-05）で、Float の Range を意味論に入れて CRuby と Spinel を比べた。
> テスト: `tests/programs/spinel_bug_float_range_each.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T28。

---

## `each` without a block on a Range starting with a Float raises TypeError right away

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
e = (1.0..2.0).each
p 1
# CRuby:  1
# Spinel: can't iterate from Float (TypeError)
```

```ruby
begin
  (1.0..2.0).each_slice(0) { |x| p x }
rescue ArgumentError => ex
  puts "ArgumentError: #{ex.message}"
rescue TypeError => ex
  puts "TypeError: #{ex.message}"
end
# CRuby:  ArgumentError: invalid slice size
# Spinel: TypeError: can't iterate from Float
```

In CRuby, `Range#each` without a block returns an Enumerator, and the TypeError "can't iterate from Float" comes only when it
is iterated. `each_slice(0)` checks its argument before iterating. In Spinel the TypeError comes from `each` itself, and
`each_slice(0)` raises it before the ArgumentError.
