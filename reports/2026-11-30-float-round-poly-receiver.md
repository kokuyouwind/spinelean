# 下書き: 型が決まらない値（poly）の `Float#round(n)` が CRuby の補正をしない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階9（docs/decisions/2026-11-30-float-mod-round.md）の目標プログラム `angle.rb` で、
> Integer と Float の両方が渡るメソッドの戻り値を `round(2)` したら、Spinel だけ答えが違った。
> 回帰テストは `tests/programs/float_round_poly.rb`（`# spinel-bug:`）。
> 束: T3・優先度: S

---

## `Float#round(ndigits)` on a value whose type is not statically known skips CRuby's half-up correction

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def pick(b, x)
  if b
    1
  else
    x
  end
end

def show(v, n)
  v.round(n)
end
puts pick(true, 2.5) + 1
puts show(pick(false, 1.005), 2)       # CRuby: 1.01     Spinel: 1.0
puts show(pick(false, 64.781995), 5)   # CRuby: 64.782   Spinel: 64.78199

x = 1.005
puts x.round(2)                        # CRuby: 1.01     Spinel: 1.01 (typed Float path is fine)
```

When the receiver is a boxed value (`sp_RbVal`), the call goes to `sp_poly_round_n` in `lib/spinel_rt.h`,
which computes `round(x * 10**n) / 10**n`. The typed Float path (`sp_float_prec_op`) lays the computation out
as CRuby's `flo_round` / `round_half_up` does, including the `(f + 0.5) / s <= x` correction and the
`float_round_overflow` / `float_round_underflow` guards, so the two paths disagree on the same value
(the comment above `sp_float_prec_op` even cites `64.781995` (#3983) as the case the correction fixes).

Expected: `sp_poly_round_n` (and probably `sp_poly_prec_n` for floor/ceil) answers what the typed path answers.
It also normalizes a `-0.0` result to `0.0`, which CRuby does not do (see the separate draft
`2026-11-30-float-round-literal-digits-negative-zero.md`).
