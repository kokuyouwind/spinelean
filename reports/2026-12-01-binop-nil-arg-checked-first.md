# 下書き: `nil % nil`・`nil / nil`・`nil ** nil` が NoMethodError ではなく TypeError になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけ方: `harness/fuzz.rb` のシード 22 の 45 本目（段階21 で見つかり、段階22 で手で縮めた）。
> ランダム差分テストは `Fuzz::KNOWN_BUGS` の `binop-nil-arg-checked-first` として、この挙動で説明できる不一致を自動で分類する。
> 回帰用の再現: `tests/programs/spinel_bug_binop_nil_arg.rb`
> 原因は `reports/2026-11-29-call-argument-evaluation-order.md`（メソッド呼び出しの引数が右から左に評価される）と同じく、
> 生成した C の関数引数の評価順に任せていること。提出するなら、あちらとまとめて1つにしてよい。
> 束: T8・優先度: B

---

## `nil % nil` raises TypeError instead of NoMethodError (operand checked before receiver)

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0], default options.
Compared with CRuby 4.0.4.

### Reproduction

```ruby
def f(c)
  x = nil
  x = 5 if c
  x % x
end

puts f(true)
puts f(false)
```

| | output |
| --- | --- |
| CRuby 4.0.4 | `0`, then `undefined method '%' for nil (NoMethodError)` |
| Spinel | `0`, then `no implicit conversion from nil to integer (TypeError)` |

The same happens for `x / x` (TypeError) and `x ** x` (`nil can't be coerced into Integer (TypeError)`).
`x + x`, `x - x`, `x * x` and `x < x` raise NoMethodError as in CRuby.
When only the receiver is nil (`x % 2`) or only the argument is nil (`7 % x`), Spinel agrees with CRuby.

### Cause (guess)

The generated C converts both operands in the arguments of one call:

```c
return sp_imod(sp_oint_val(lv_x, "%"), sp_oint_arg(lv_x));
```

`sp_oint_val` raises NoMethodError for a nil receiver and `sp_oint_arg` raises TypeError for a nil argument.
C leaves the evaluation order of function arguments unspecified, and gcc evaluates the second argument first,
so the argument check wins. Ruby checks the receiver first (the method lookup on nil fails before `Integer#%`
ever looks at its argument). Sequencing the receiver check before the argument conversion would fix it.
This is the same root cause as the right-to-left argument evaluation of method calls.
