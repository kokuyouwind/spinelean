# 下書き: 組み込みのコレクションの inject・find_index・any?・sort_by のブロックの値つき break

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階46（2026-12-02）で、組み込みの Array・Range・Hash の Enumerable のメソッドを意味論に入れるとき、
> ブロックの `break` の値を CRuby と Spinel で比べた。
> テスト: `tests/programs/builtin_enum_break_refused.rb`・`builtin_enum_sort_by_break.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T16。

---

## `break value` in some Enumerable blocks is refused or loses the method

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p [1, 2].inject(0) { |s, x| break 5 }      # CRuby: 5
p({ 1 => 2 }.inject(0) { |s, pr| break 6 }) # CRuby: 6
p [1, 2].find_index { |x| break 9 }        # CRuby: 9
p (1..2).any? { |x| break 8 }              # CRuby: 8
```

Spinel refuses to compile each of these lines:

- `inject(init)`: `unsupported expression: ... (BreakNode)`
- `find_index` / `any?`: `builtins/enumerable.rb:439: unsupported condition (non-bool): ... (YieldNode)` (line 324 for `any?`)

`break` without a value inside a condition works; only a `break` whose value makes the block's type non-boolean (or the
`inject` accumulator's type different) is refused.

A related case compiles but fails at run time: when the block of `sort_by` always breaks, Spinel reports
`undefined method 'sort_by' for an instance of Array (NoMethodError)`:

```ruby
x = [3, 1, 2]
p x.sort_by { |k| break 9 }   # CRuby: 9, Spinel: NoMethodError
```

`x.sort_by { |k| break 9 if k == 2; k }` works in Spinel (prints 9).

Expected: the value of `break` becomes the value of the method call, as in CRuby.
