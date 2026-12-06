# 下書き: ブロックなしでしか呼ばないメソッドの `yield` の値の型が決まらず、コンパイルできない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: ランダム差分テスト（`harness/fuzz.rb --seed 14 --count 400`）の 119・172・353・385 番の
> `spinel-compile-error`。シード 9〜14 で毎回数件出ていた。段階12（2026-12-01）で最小化した。
> テスト: `tests/programs/spinel_bug_blockless_yield.rb`（`# spinel-bug:`）。
> ファザーは、ブロックなしの呼び出しにすべて `{ |__y| 0 }` を付けると Spinel がコンパイルできるものを
> `spinel-bug:blockless-yield-untyped`（既知）に分類する（`Fuzz.explain_compile_error`）。
> 束: T4・優先度: A

---

## A method that is only called without a block: the value of its `yield` has no type, and the generated C does not compile

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def pick(x)
  if x == 1
    yield(x)
  else
    5
  end
end

puts pick(3)
# CRuby: 5
# Spinel: C compilation failed
#   t.rb:3: error: incompatible types when assigning to type 'sp_int' {aka 'long int'} from type 'sp_RbVal'
```

The `yield` branch is never taken, so the program runs fine in CRuby. Spinel seems to give the
value of `yield` no concrete type when the method is never called with a block (it stays `sp_RbVal`),
and then emits C that mixes it with the `sp_int` of the other branch.

The same happens when the value is used in arithmetic (`10 / yield(x)`: incompatible type for argument 2
of `sp_idiv`), in `a && yield(x)` (type mismatch in conditional expression), or is assigned to a local
first (`y = pick(3); puts y`). When the call is the direct argument of `puts`, Spinel refuses it at compile time
instead:

```ruby
class K
  def f
    yield(1)
  end
end
puts K.new.f
# CRuby: LocalJumpError (no block given (yield))
# Spinel: unsupported puts argument: node 12 (CallNode `f`) recv=CallNode/ty1000 argc=0
#         1 refusal, nothing written
```

If the same method is also called with a block somewhere in the program (`puts pick(1) { |v| v + 1 }`),
everything compiles and agrees with CRuby. So the type of `yield` seems to come only from the blocks
given at the call sites.

A possible fix: at a call site without a block, `yield` always raises LocalJumpError, so its value could
be typed as "never returns" (or nil) and not take part in the type of the surrounding expression.
