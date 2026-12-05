# 下書き: Range#last(n) が、空の Range や終わりのない Range でも先に負の n を ArgumentError にする

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階100（2026-12-05）で、`Range#last(n)`（CRuby 4.0.4 の `rb_int_range_last`）を意味論に入れて CRuby と Spinel を比べた。
> テスト: `tests/programs/spinel_bug_range_last_arg_order.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T29。

---

## `Range#last(n)` checks for a negative `n` before it checks for an empty or endless Range

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p (5..1).last(-1)
begin
  (1..).last(-1)
rescue RangeError
  puts "RangeError"
rescue ArgumentError
  puts "ArgumentError"
end
# CRuby:  []
#         RangeError
# Spinel: negative array size (ArgumentError)
```

CRuby's `range_last` raises RangeError for an endless Range before it looks at the argument, and
`rb_int_range_last` returns `[]` for an empty Integer Range before it converts `n`. Spinel's `last(n)` raises
ArgumentError for a negative `n` first. This only matters for a negative count, so it is an edge case, but the
first line ends the program in Spinel where CRuby prints `[]`.
