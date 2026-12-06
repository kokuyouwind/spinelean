# 下書き: String の Range の `min`・`count`・`reverse_each` と、String と Integer の Range の端の違い

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階118（2026-12-06）で String の Range を意味論に入れるとき、CRuby 4.0.4 の `range_min`・`range_count`・`range_init`・
> `range_reverse_each` と Spinel を比べた。
> テスト: `tests/programs/spinel_bug_string_range.rb`。ふつうの形（`each`・`to_a`・`include?`・`cover?`・`min`・`max`・`when` の範囲など）は
> `tests/programs/string_range.rb` で CRuby と一致する。
> 束: T30・優先度: B

---

## String ranges: `min` of an exclusive range, `count` of an endless range, and two error classes differ from CRuby

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p ("9"..."11").min
# CRuby:  nil
# Spinel: "10"
```

CRuby's `range_min` (range.c) does not iterate when no block is given: it compares the two ends with `<=>` and returns
`nil` because `"9" <=> "11"` is `1`. Spinel walks the members (`"9"`, `"10"`) and returns the smallest one.
(`max` of an exclusive String range does iterate in CRuby, and Spinel agrees there.)

```ruby
p ("a"..).count
# CRuby:  Infinity
# Spinel: cannot convert endless range to an array (RangeError)
```

```ruby
p (.."a").count
# CRuby:  Infinity
# Spinel: can't iterate from NilClass (TypeError)
```

CRuby's `range_count` returns `Float::INFINITY` for a beginless or endless range before it tries to iterate.

```ruby
begin
  r = ("a"..1)
  p r
rescue ArgumentError => e
  p e.message
end
# CRuby:  "bad value for range"
# Spinel: no implicit conversion of String into Integer (TypeError)
```

CRuby's `range_init` raises `ArgumentError` ("bad value for range") when `"a" <=> 1` is `nil`.

```ruby
begin
  ("a"..).reverse_each { |c| p c }
rescue TypeError => e
  p e.message
end
# CRuby:  "can't iterate from NilClass"
# Spinel: cannot convert endless range to an array (RangeError)
```

CRuby's `range_reverse_each` raises `TypeError` for an endless range.

Expected: the same values and exception classes as CRuby.
