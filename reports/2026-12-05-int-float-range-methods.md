# 下書き: 始まりが Integer で終わりが Float の Range で、ブロックつきの `sum`・初期値つきの `inject`・`sort_by` が NoMethodError

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階98（2026-12-05）で、始まりが Integer で終わりが Float の Range（`1..2.5`）の繰り返しを意味論に入れて
> CRuby と Spinel を比べた。
> テスト: `tests/programs/spinel_bug_int_float_range_methods.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T28。

---

## `sum`, `inject(init)` and `sort_by` raise NoMethodError on a Range from an Integer to a Float

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p (1..2.5).sum { |i| i }
p (1..2.5).inject(10) { |a, i| a + i }
p (1..2.5).sort_by { |i| -i }
# CRuby:  3
#         13
#         [2, 1]
# Spinel: undefined method 'sum' for an instance of Range (NoMethodError)
```

CRuby iterates a Range like `1..2.5` with Integers (`range_each` calls `succ` while the value does not pass the end), so
every Enumerable method works. Spinel already handles `each`, `map`, `select`, `count`, `inject` without an initial value,
`find`, `group_by`, `each_slice` and others on the same Range, and all three calls above work on `1..3`. Each of the three
calls raises NoMethodError when it is the first line of a program; `inject(:+)` and `count(2)` behave the same way.
