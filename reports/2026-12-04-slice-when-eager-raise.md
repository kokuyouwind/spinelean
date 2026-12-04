# 下書き: chunk・chunk_while・slice_when が区切りを先に全部作り、ブロックの例外や break の前の区切りを渡さない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階80（2026-12-04）で、`slice_when`・`chunk_while` のブロックが例外を起こす形を意味論に入れ、
> CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_slice_when_eager_raise.rb`。
> 一覧: `reports/README.md` の束 T24。

---

## `chunk` / `chunk_while` / `slice_when` compute every chunk before yielding the first one

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
begin
  [1, 2, 0, 3, -1].slice_when { |a, b|
    raise ArgumentError, "negative" if b < 0
    b < a
  }.each { |r| p r }
rescue ArgumentError => e
  puts e.message
end
# CRuby:  [1, 2] / negative
# Spinel: negative

begin
  [1, 2, -1].chunk { |x|
    raise ArgumentError, "neg" if x < 0
    x.odd?
  }.each { |k, v| p v }
rescue ArgumentError => e
  puts e.message
end
# CRuby:  [1] / neg
# Spinel: neg

n = 0
[1, 2, 0, 3, 1].slice_when { |a, b| n += 1; b < a }.each { |r| break }
p n
# CRuby:  2
# Spinel: 4
```

CRuby's enumerators for `chunk`, `chunk_while` and `slice_when` (`enum.c`, `chunk_ii` / `slicewhen_ii`) call the
block for each element as `each` goes, and yield a chunk as soon as it is closed. So the chunks closed before an
exception (or before `break` in the `each` block) are already yielded, and the block is not called for the rest.
Spinel seems to build all the chunks first and then iterate over them, so a block that raises, prints, or counts
behaves differently. Results agree when the block has no side effects and does not raise.
