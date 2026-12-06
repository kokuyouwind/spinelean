# 下書き: `Integer#ceil(-n)` などが int64 を超えるとき、例外にならず違う値を返す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階14（2026-12-01）で Integer の桁数つきの丸めを足すときに、CRuby と固定した Spinel の挙動を比べた。
> ランダム差分テスト（`harness/fuzz.rb --seed 41 --count 300` の 16 番、`spinel-differs`）でも同じ形が出た。
> テスト: `tests/programs/int_round_digits_overflow.rb`・`tests/programs/int_round_digits_big.rb`（`# spinel-bug:`）。
> 意味論の Spinel モードは、これらを対象外（`outOfModel`）にしている。
> 束: T11・優先度: B

---

## `Integer#ceil/floor/round` with negative digits silently return a wrong value when the result does not fit in int64

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
puts 9223372036854775807.ceil(-1)
# CRuby:  9223372036854775810
# Spinel: 9223372036854775800

puts 1234.ceil(-19)
# CRuby:  10000000000000000000
# Spinel: 0
```

Other integer operations in Spinel raise `RangeError (integer overflow in ...)` when the result leaves int64
(for example `9223372036854775807 + 1`), but these return a wrong value without an error.
The second case also happens with a small receiver: `10 ** 19` does not fit in int64, and the result is `0`.
Results that fit (`1234.ceil(-18)` → `1000000000000000000`, `-1234.floor(-2)` → `-1300`) are correct.

A related difference: CRuby raises `RangeError (integer 2147483648 too big to convert to 'int')` for
`1234.floor(2147483648)`, while Spinel returns `1234`.

Expected: raise `RangeError` (as for other overflows), or compute the same value as CRuby.
