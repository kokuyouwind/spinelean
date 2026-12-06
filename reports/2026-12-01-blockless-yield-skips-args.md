# 下書き: ブロックなしで呼ばれたメソッドの `yield(e)` が、引数 e を評価しない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: ランダム差分テスト（`harness/fuzz.rb --seed 21 --count 300` の 247 番、`spinel-differs`。
> CRuby は ZeroDivisionError、Spinel は LocalJumpError）。段階12（2026-12-01）で最小化した。return とは関係なく、以前からある挙動。
> テスト: `tests/programs/spinel_bug_yield_args_skipped.rb`（`# spinel-bug:`）。
> ファザーは `yield(e)` を `block_given? ? yield(e) : yield(0)` に書き換えて意味論で再現できるものを
> `spinel-bug:blockless-yield-skips-args`（既知）に分類する。
> 束: T9・優先度: B

---

## `yield(e)` in a method called without a block does not evaluate `e`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def arg
  puts "arg"
  1
end

def f
  yield(arg)
end

f
# CRuby:  prints "arg", then LocalJumpError (no block given (yield))
# Spinel: LocalJumpError only ("arg" is not printed)
```

Ruby evaluates the arguments of `yield` first, and raises LocalJumpError only when it tries to call
the missing block. Spinel seems to replace the whole `yield(...)` with the LocalJumpError at a call site
without a block, so side effects and errors of the arguments disappear:

```ruby
def f(x)
  yield(1 / x)
end
f(0)
# CRuby: ZeroDivisionError (divided by 0)    Spinel: LocalJumpError
```

When the method is called with a block, the arguments are evaluated as expected.
