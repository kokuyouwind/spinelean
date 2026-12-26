# known-diff: spinel-float-round-15-digits-decimal
# Float#round(ndigits) の ndigits ≧ 15（CRuby は有理数で計算する。rb_flo_round_by_rational）。
# 意味論の CRuby モードはその計算の手順（有理数の四捨五入と、約分した分子・分母の Integer#fdiv）を写す。
# Spinel は 10 進の文字列に直して丸める別の計算で、CRuby と違う値になることがある（reports/2026-12-01-float-round-15-digits.md）。
# 意味論の Spinel モードは、その計算（正確な10進の丸め）を写す（docs/decisions/2026-12-26-numeric-methods.md）
puts 0.1.round(16)
puts 1.23456789012345678.round(15)
puts 7.110072311360745e-09.round(22)
puts 1.0e-20.round(25)
puts 6.8658229655890285e-15.round(30)
puts 2.0667484505923977e-303.round(345)
puts -1.0e-17.round(16)
puts 10.6.round(15)
puts -10.184399793733979.round(15)
puts 2.68142e-318.round(318)
puts 0.00871121103164255.round(18)
