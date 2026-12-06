# 下書き: ブロックに値つき break があると、その結果を渡した `p(yield(a))` のメソッドが C のコンパイルエラーになる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階35 のランダム差分テストで「未分類」として残った 603 番シードの 291 番（`--builtins`）。
> 段階36 で縮小して原因を絞った。ファザーは `harness/fuzz.rb` の `COMPILE_BUGS` の `yield-break-poly-result` に分類する。
> テスト: `tests/programs/yield_break_poly_result.rb`（`# spinel-bug:`）。
> 束: T4・優先度: A

---

## A call whose block has a valued `break` makes the result of another call to the same method untyped

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def y0(a)
  p(yield(a))
end
x = y0(3) { |y| break 7 if y > 100; -4 }
z = y0(x) { |y| x }
# CRuby:  prints -4 twice
# Spinel: C compilation fails
#   error: incompatible types when assigning to type 'sp_int' {aka 'long int'} from type 'sp_RbVal'
```

All of these compile fine: dropping the `break`, dropping `p(...)` around the `yield`, not assigning the second call (`y0(x) { |y| x }`
alone), or passing a literal instead of `x`. It needs the valued `break`, `p(yield(...))`, a call passing the first result as the argument,
and the result of that call being assigned. It looks like the `break` makes the type of `x` (and the return type of `y0`) unresolved (`RbVal`),
and the `p` return value is then assigned to an `int` local in the inlined copy of the method.
