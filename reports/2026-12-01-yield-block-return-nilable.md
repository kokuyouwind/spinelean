# 下書き: nil になりうる Integer を yield するメソッドに、return するブロックを渡すと C のコンパイルエラーになる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階16（2026-12-01）のランダム差分テスト（シード 42、`--procs`、30 番）で Spinel の C コンパイルエラーが1件出た。
> 段階17 で手で縮めて、原因が「ブロックの中の `return` の後に置く値の型」だと分かった（段階16 の proc はブロックの引数の型を
> nil になりうる Integer にしていただけだった）。
> テスト: `tests/programs/yield_block_return_nilable.rb`（`# spinel-bug:`）。ランダム差分テストは `harness/fuzz.rb` の
> `explain_compile_error` が、`yield` のブロックの `return` を外すとコンパイルできるものをこのバグに分類する。
> 束: T4・優先度: A

---

## A block ending in `return` breaks the C build when the yielded value is a nilable Integer

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def bump(x)
  v = yield(x)
  if v == nil
    0
  else
    v + 1
  end
end

def first(x)
  bump(x) { |y| return 1 }
end

puts bump(3) { |y| y }
puts bump(nil) { |y| y }
puts first(5)
# CRuby:  4, 0, 1
# Spinel: C compilation fails
#   error: incompatible types when assigning to type 'sp_oint' from type 'int'
```

The `yield` in `bump` is inlined for the block in `first`. The block body becomes a statement expression that runs
`return 1LL;` and then ends with a placeholder `0;`:

```c
sp_oint lv__y1_v = sp_oint_of(0);
...
lv__y1_v = ({ lv_y__bp5first_7 = lv__y1_x;
return 1LL;
0;  0;});
```

Because `bump` is also called with `nil`, the yielded value has the nilable Integer type `sp_oint`, so the `int`
placeholder does not fit. The same happens when the value is used directly, for example `yield(x).to_s`
(`incompatible type for argument 1 of 'sp_int_opt_to_s'`) or `yield(x) + 1` (`... of 'sp_oint_val'`), and with a
`sp_RbVal` yield value (`incompatible type for argument 1 of 'sp_box_int'`).

When every call yields a plain Integer (no `nil`), the same program compiles and prints the same as CRuby.

Expected: the same output as CRuby (the placeholder after `return` should have the type of the yielded value,
for example `sp_oint_nil()` / `sp_box_nil()`).
