# 下書き: `Float#round(n)` が -0.0 になるとき、桁数がリテラルだと 0.0 を返す（変数なら -0.0）

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階9（Float の `%` と `round(n)`。docs/decisions/2026-11-30-float-mod-round.md）で
> CRuby 4.0.4 と固定した Spinel の `round(n)` を比べたときに見つけた。回帰テストは `tests/programs/float_round_neg_zero.rb`（`# spinel-bug:`）。
> 束: T3・優先度: B

---

## `Float#round(ndigits)` drops the sign of a negative zero result when ndigits is a literal

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
x = -0.001
n = 2
puts x.round(n)   # CRuby: -0.0   Spinel: -0.0
puts x.round(2)   # CRuby: -0.0   Spinel: 0.0
puts -1.0e-5.round(4)  # CRuby: -0.0   Spinel: 0.0
```

The same call answers differently depending on whether the digit count is a literal or a variable.
With a literal, the generated C wraps `sp_float_prec_op` as

```c
double _r = sp_float_prec_op(_t1, 2, SP_PREC_ROUND); (_t1 != 0.0 && _r == 0.0) ? 0.0 : _r;
```

which turns a `-0.0` result into `0.0`. `sp_float_prec_op` itself already returns `-0.0` here, as CRuby's
`flo_round` does (`round_half_up(-0.001, 100.0)` is `-0.0`, and `-0.0 / 100.0` is `-0.0`).
(When the value is small enough that `float_round_underflow` applies, both CRuby and Spinel answer `0.0`,
e.g. `-1.0e-20.round(2)`; this report is only about the case before that.)

Expected: `-0.0` in both forms, as in CRuby.
