# when のパターンが int64 の外の Integer のリテラル。Spinel は Bignum にして CRuby と一致する。
# Lean の Spinel モードも Bignum の値として比べる（big_literal.rb と同じ。docs/decisions/2026-12-18-bignum.md）
x = 3
puts(case x when 99999999999999999999 then "big" when 3 then "three" end)
