# 下書き: `/` `%` の右辺の定数式があふれると、RangeError にならずにラップアラウンドする

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけ方: `harness/fuzz.rb`（seed 2 の 110 番と 220 番を縮小）。ランダム差分テストは
> `Fuzz::KNOWN_BUGS` の `const-divisor-wraps` として、この挙動で説明できる不一致を自動で分類する。
> 回帰用の再現: `tests/programs/spinel_bug_const_divisor.rb`
> 束: T11・優先度: B

---

## An overflowing constant divisor of `/` or `%` wraps silently instead of raising

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0], default `--int-overflow=raise`.
Compared with CRuby 4.0.4.

### Reproduction

```ruby
puts(5 % (9223372036854775807 + 1))
puts(-1 / (9223372036854775807 + 1))
```

| | output |
| --- | --- |
| CRuby 4.0.4 | `5`, `-1` |
| Spinel | `-9223372036854775803`, `0` (exit 0) |

`puts(9223372036854775807 + 1)` alone raises `integer overflow in + (RangeError)` in Spinel,
as documented for `--int-overflow=raise`. When the same constant expression is the right-hand
side of `/` or `%`, it is folded at compile time with two's-complement wrap-around
(`9223372036854775808` becomes `-9223372036854775808`) and the program prints a value that
neither CRuby nor the documented overflow modes produce.

Multiplication behaves the same, and the wrapped divisor can even become zero:

```ruby
puts(0 % (2 * -9223372036854775808))   # CRuby: 0, Spinel: ZeroDivisionError
```

The left-hand side is not affected (`puts((9223372036854775807 + 1) % 7)` raises `RangeError`),
and neither is a divisor that uses a variable (`x = 9223372036854775807; puts(5 % (x + 1))`
raises `RangeError`).

### Generated C

```c
sp_oint _t1 = sp_oint_of(sp_imod(5LL, (-9223372036854775807LL - 1)));
sp_oint _t2 = sp_oint_of(sp_idiv(-1LL, (-9223372036854775807LL - 1)));
```

### Expected

Either `integer overflow in + (RangeError)` like the unfolded expression (default
`--int-overflow=raise`), or the CRuby result if the constant is promoted to a Bignum
(as Spinel already does for integer literals outside int64).
