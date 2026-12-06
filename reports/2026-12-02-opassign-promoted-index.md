# 下書き: 昇格しうる Integer への `x *= a[i]` が C のコンパイルエラーになる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階35 のランダム差分テストで「未分類」として残った 604 番シードの 61 番（`--builtins`）。
> 段階36 で縮小して原因を絞った。ファザーは `harness/fuzz.rb` の `COMPILE_BUGS` の `opassign-promoted-index` に分類する。
> テスト: `tests/programs/opassign_promoted_index.rb`（`# spinel-bug:`）。
> 束: T5・優先度: A

---

## `x *= a[i]` on an auto-promoted Integer passes an `int` to `sp_bigint_mul`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
x = 3
a = [2147483647, 5]
w = 3
while w > 0
  w -= 1
  x *= a[0]
end
puts x
# CRuby:  29710560901343952451059843069
# Spinel: C compilation fails
#   error: passing argument 2 of 'sp_bigint_mul' makes pointer from integer without a cast [-Werror=int-conversion]
```

`x = x * a[0]`, `x *= v` (a local variable) and `x *= 2147483647` (a literal) all compile and give the CRuby value.
Only the operator-assignment with an array element on the right fails, so the promoted-variable path seems to skip converting an `int`
element to a bigint for `op=` with an index expression.
