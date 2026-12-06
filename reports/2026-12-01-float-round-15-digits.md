# 下書き: `Float#round(n)` の `n ≥ 15` が CRuby と違う値を返す（10 進に直して丸める計算の誤差）

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階15（2026-12-01）で 15 桁以上の `Float#round(n)` を意味論に足すときに、ランダムな値
> （約 1,200 件）で CRuby と固定した Spinel を比べたところ、約 2% で値が違った。
> テスト: `tests/programs/float_round_digits15.rb`（`# known-diff:`）。意味論の Spinel モードはこの範囲を対象外（`outOfModel`）にしている。
> 分類: 下の 1・3 は Spinel 側の誤差（CRuby とも、正確な値の四捨五入とも違う）。2 は CRuby 自身の丸め（Spinel の方が正確な値に近い）
> なので、報告するなら 1・3 だけにする。
> 束: T3・優先度: C

---

## `Float#round(ndigits)` with `ndigits >= 15` sometimes differs from CRuby

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
puts 10.6.round(15)
# CRuby:  10.6
# Spinel: 10.600000000000001

puts 0.00871121103164255.round(18)
# CRuby:  0.00871121103164255
# Spinel: 0.008711211031642551

puts 2.68142e-318.round(318)
# CRuby:  3.0e-318
# Spinel: 2.0e-318
```

For `ndigits >= 15` CRuby rounds the exact value of the float as a Rational (`rb_flo_round_by_rational`),
and Spinel rounds its decimal expansion (`sp_prec_decimal_round` in `lib/sp_core.c`). The decimal approach itself
is fine, but when the cut digit rounds away from zero, the result is computed as `r + 1.0 / pow(10, nd)` in double
arithmetic and printed back with `%.*f`. That addition is not exact, so the printed value can land one unit off
(`10.6.round(15)`: `r` is `10.599999999999999`, and `r + 1e-15` prints as `10.600000000000001`).
For very small values (`2.68142e-318.round(318)`), `pow(10, 318)` overflows to infinity, so the step is `0.0`
and the result stays truncated toward zero.

Expected: the same value as CRuby. Adding one unit to the truncated decimal string (as decimal digits) and converting
that string with `strtod` once would avoid the double addition.

(Not a Spinel bug, for reference: `-10.184399793733979.round(15)` gives `-10.18439979373398` in CRuby and
`-10.184399793733979` in Spinel. Here CRuby converts the numerator `10184399793733979` (larger than 2^53) to double
before dividing, which rounds it; Spinel's answer is the exact one.)
