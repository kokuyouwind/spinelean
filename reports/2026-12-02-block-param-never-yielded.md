# 下書き: 一度も呼ばれないブロックの引数を、Integer でも呼ばれるメソッドに渡すと C のコンパイルエラーになる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階37 のランダム差分テスト（シード 703、56 番、`--builtins`）で「未分類」として残った。
> 手で縮小した。ファザーは `harness/fuzz.rb` の `COMPILE_BUGS` の `block-param-never-yielded` に分類する。
> テスト: `tests/programs/block_param_never_yielded.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T4（yield の結果・ブロックの引数の型が決まらないときの C のコンパイルエラー）。

---

## A block parameter of a block that is never called is untyped, and passing it to a method that is also called with integers fails to compile

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def m0(&b)
  1
end

def m1(a, b)
  b - a
end

m0 { |y| m1(1, y) }
puts m1(3, 4)
# CRuby:  1
# Spinel: C compilation fails
#   error: incompatible type for argument 1 of 'sp_poly_opnd_i'
#   note: expected 'sp_RbVal' but argument is of type 'sp_int' {aka 'long int'}
```

`m0` never calls its block, so `y` has no type and becomes `sp_RbVal`. `m1(1, y)` then unboxes `y` to an `sp_int` and passes it to
`sp_poly_opnd_i`, which expects an `sp_RbVal`. If `m1` is not also called with integers (remove `puts m1(3, 4)`), or if `m0` yields
an Integer to the block, it compiles. `m1(y, 1)` fails in the same way.
Related to the other "untyped block value" drafts (blockless-yield-untyped, proc-arg-yield-poly).
