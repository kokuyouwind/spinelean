# 下書き: String の Range の `step` に String の幅を渡すと TypeError、始まりのない Range の `step` の例外の違い

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階119（2026-12-06）で String の Range の `step` を意味論に入れるとき、CRuby 4.0.4 の `range_step` と Spinel を比べた。
> テスト: `tests/programs/spinel_bug_string_range_step.rb`。整数の幅の `step`・`%`（`tests/programs/string_range_step.rb`）は CRuby と一致する。
> 束: T30・優先度: B

---

## String ranges: `step` with a String step raises TypeError, and `step` on a beginless range raises a different error class

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
s = []
("a".."aaa").step("a") { |x| s << x }
p s
# CRuby:  ["a", "aa", "aaa"]
# Spinel: no implicit conversion of String into Integer (TypeError)
```

Since Ruby 3.4, `Range#step` with a non-Integer step advances with `+` (range.c, `range_step`). For a String range with a String
step, CRuby yields `"a"`, `"a" + "a"`, ... while the value stays below the end. Spinel seems to convert the step to an Integer.
(With an Integer step, such as `("a".."k").step(3)`, Spinel matches CRuby.)

```ruby
begin
  (.."e").step(2) { |c| p c }
rescue ArgumentError => e
  p e.message
end
# CRuby:  "#step iteration for beginless ranges is meaningless"
# Spinel: can't iterate from NilClass (TypeError)
```

CRuby's `range_step` raises `ArgumentError` for any beginless range when a block is given (`(..5).step(2) { }` too).

Expected: the same values and exception classes as CRuby.
