# 下書き: `Float#round(n)`（n < 0）を倍精度で計算するので、2^53 を超える値で CRuby と違う

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階9（docs/decisions/2026-11-30-float-mod-round.md）。回帰テストは
> `tests/programs/float_round_neg_digits.rb`（`# known-diff: spinel-float-round-negative-digits-double`。意味論の Spinel モードでは対象外）。
> Spinel のソースのコメント（`sp_float_round_half_p` の上）に「負の桁数はまだ倍精度で割って掛けている」とあり、
> 既知の未実装の可能性が高い。出すなら重複がないか確かめてから。

---

## `Float#round` with a negative digit count rounds in double arithmetic

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
puts 9.2233720368547e18.round(-1)   # CRuby: 9223372036854700030   Spinel: 9223372036854700032
puts 123.456.round(-400)            # CRuby: 0                      Spinel: RangeError (float NaN out of range of integer)
puts 2.5.round(2**31)               # CRuby: RangeError (integer 2147483648 too big to convert to 'int')   Spinel: 2.5
```

CRuby's `flo_round` handles `ndigits < 0` as `rb_int_round(flo_to_i(num), ndigits, mode)`: the float is
truncated to an Integer first and then rounded exactly as an Integer. Spinel computes
`round(x / 10**-n) * 10**-n` in double, so the result is rounded again to a double (the first line), and
`10**400` overflows to Infinity, giving `x / Inf * Inf = NaN` (the second line).
The third line is a smaller difference: CRuby converts the digit count with `NUM2INT`.

---

> 追記（2026-12-01、BalasRuby 段階13。docs/decisions/2026-12-01-fuzz-proc-float-floor.md）: `Float#floor(n)` / `Float#ceil(n)`（n < 0）も
> 同じ経路（`src/codegen_call_recv.c` の `is_round_family`）で倍精度で計算していて、同じ違いが出る。出すなら1つの issue にまとめる。
> 回帰テストは `tests/programs/float_floor_ceil_neg_digits.rb`（同じ `known-diff`）。

```ruby
puts 9.2233720368547e18.floor(-1)   # CRuby: 9223372036854700030   Spinel: 9223372036854700032
puts 123.456.floor(-400)            # CRuby: 0                      Spinel: RangeError (float NaN out of range of integer)
```

CRuby's `rb_float_floor` / `rb_float_ceil` convert with `floor` / `ceil` to an Integer first and then call
`rb_int_floor` / `rb_int_ceil`, which are exact.
