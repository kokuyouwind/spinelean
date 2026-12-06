# 下書き: 別のメソッドに渡した proc の中で yield するメソッドを呼ぶと、C の型が合わずコンパイルできない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階16（2026-12-01）のランダム差分テスト（シード 42、`--procs`、30 番）で Spinel の C コンパイルエラーが1件出た。
> 段階17 で縮めた（段階16 で疑った proc の `return` や `yield` のブロックの `return` は関係なかった）。
> テスト: `tests/programs/proc_arg_yield_poly.rb`（`# spinel-bug:`）。ランダム差分テストは `harness/fuzz.rb` の
> `explain_compile_error` が、proc をほかのメソッドに渡さない形（`hN(q, e)` を `q.call(e)`）に書き換えるとコンパイルできるものを
> このバグに分類する。
> 束: T4・優先度: A

---

## Calling a yielding method inside a proc that is passed to another method breaks the C build

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def div(x)
  12 / yield(x)
end

def run(f)
  f.call(5)
end

puts div(3) { |y| y - 1 }
puts run(proc { |y| div(y) { |z| 1 } })
# CRuby:  6, 12
# Spinel: C compilation fails
#   error: incompatible types when assigning to type 'sp_RbVal' from type 'sp_int' {aka 'long int'}
```

Because the proc is passed to `run`, the type of its parameter `y` is not inferred and stays `sp_RbVal`. `div` is then
called with a `sp_RbVal` argument, so its result type becomes `sp_RbVal`. When `div` is inlined into the proc body, the
result temporary is declared as `sp_RbVal`, but the division is emitted with the Integer-only `sp_idiv` (the block there
returns the Integer `1`):

```c
sp_RbVal _t6 = sp_box_nil();
_t6 = sp_idiv(12LL, ({ lv_z = lv__y5_x; ...; 1LL; }));
```

The reverse mismatch also happens: in the program the fuzzer found, the top-level call used `sp_poly_div` (a `sp_RbVal`)
and assigned it to a `sp_int` local (`incompatible types when assigning to type 'sp_int' from type 'sp_RbVal'`).

If the proc is called directly (`proc { |y| div(y) { |z| 1 } }.call(5)`) instead of being passed to `run`, the program
compiles and prints the same as CRuby.

Expected: the same output as CRuby (box the `sp_idiv` result, or use `sp_poly_div` in both places).
