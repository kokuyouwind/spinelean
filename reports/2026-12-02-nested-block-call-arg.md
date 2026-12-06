# 下書き: `&b` の Proc の呼び出しの引数に同じ Proc の呼び出しを入れてメソッドを2回呼ぶと C のコンパイルエラーになる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階35 のランダム差分テストで「未分類」として残った 604 番シードの 30 番（`--builtins`）。
> 段階36 で縮小して原因を絞った。ファザーは `harness/fuzz.rb` の `COMPILE_BUGS` の `nested-block-call-arg` に分類する。
> テスト: `tests/programs/nested_block_call_arg.rb`（`# spinel-bug:`）。
> 束: T4・優先度: A

---

## Nested `b.call(x / b.call(x))` fails to compile when the method is called twice

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def m0(p0, &b)
  b.call(p0 / b.call(p0))
end
puts m0(5) { |y| y + 1 }
puts m0(6) { |y| 7 }
# CRuby:  1, 7
# Spinel: C compilation fails
#   error: incompatible types when assigning to type 'sp_RbVal' from type 'sp_int' {aka 'long int'}
```

With a single call to `m0` it compiles, and `b.call(b.call(p0))` (no arithmetic around the inner call) compiles with two calls too.
Two different blocks are not needed (calling `m0(5) { |y| y + 1 }` twice also fails).
It looks like the `&b` proc parameter's type becomes polymorphic (`sp_RbVal`) when there are two call sites, and the division of an
`int` by the polymorphic result is then assigned to an `int` temporary without a conversion.
