# 下書き: メソッド呼び出しの引数が右から左に評価される

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけ方: `harness/fuzz.rb`（seed 2 の 322 番を縮小）。ランダム差分テストは
> `Fuzz::KNOWN_BUGS` の `call-args-right-to-left` として、この挙動で説明できる不一致を自動で分類する。
> 回帰用の再現: `tests/programs/spinel_bug_call_arg_order.rb`
> 束: T8・優先度: B

---

## Arguments of a method call are evaluated right-to-left when both can raise

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0], default `--int-overflow=raise`.
Compared with CRuby 4.0.4.

### Reproduction

```ruby
def f(a, b)
  0
end

def g(z)
  5 % z
end

def t(z, x)
  f(g(z), x + 1)
rescue ZeroDivisionError
  puts "ZeroDivisionError"
rescue RangeError
  puts "RangeError"
end

t(0, 9223372036854775807)
```

| | output |
| --- | --- |
| CRuby 4.0.4 | `ZeroDivisionError` |
| Spinel | `RangeError` |

Ruby evaluates arguments left to right, so `g(z)` raises `ZeroDivisionError` before `x + 1`
is evaluated. With `--int-overflow=raise`, `x + 1` would raise `RangeError` only if it were
evaluated first.

(CRuby never raises `RangeError` here, because `x + 1` becomes a Bignum. The point is the
order: under Spinel's own overflow rule, the left argument still has to be evaluated first,
so the expected result is `ZeroDivisionError`.)

### Cause (guess)

The generated C passes both argument expressions directly to the callee:

```c
_t1 = sp_oint_of(sp_f(sp_g(lv_z), sp_int_add(lv_x, 1LL)));
```

C leaves the evaluation order of function arguments unspecified, and gcc evaluates the
second argument first here. Arguments whose evaluation may raise (or have other side
effects) need to be sequenced into temporaries in left-to-right order.

Calls whose arguments print (`f(g(1), g(2))` where `g` calls `puts`) were already in the
right order in our tests, so it seems only "may raise" is not treated as a side effect.

The same shape without a method in the left argument (`f(5 % z, x + 1)`) behaves the same,
and so do the two operands of `/` and `%` (`g(z) % (x + 1)` raises `RangeError`; the C is
`sp_imod(sp_g(0LL), sp_int_add(lv_x, 1LL))`). `+`, `-`, `*` and comparisons were evaluated
left to right in our tests.

### Variant: a hoisted argument runs before the arguments to its left

<!-- upstream-check expect-stdout:
RangeError
-->
```ruby
def f(a, b, c)
  0
end

def g(z)
  5 % z
end

def t(x, z)
  f(x + 1, g(z), g(1))
rescue ZeroDivisionError
  puts "ZeroDivisionError"
rescue RangeError
  puts "RangeError"
end

t(9223372036854775807, 0)
```

Spinel prints `ZeroDivisionError`. Under `--int-overflow=raise`, `x + 1` is the first argument
and should raise `RangeError` before `g(z)` runs. The generated C moves `g(z)` into a
temporary before the call (`_t3`) while `x + 1` stays inline:

```c
_t1 = sp_oint_of(sp_f(sp_int_add(lv_x, 1LL), _t3, sp_g(1LL)));
```

(CRuby prints `ZeroDivisionError` here only because `x + 1` does not overflow in CRuby.)
