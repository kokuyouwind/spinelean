# Float の divmod で CRuby と Spinel が違う形（意味論は CRuby に合わせる。docs/decisions/2026-12-13-float-arrays.md）
# spinel-bug: reports/2026-12-13-float-divmod-inf-range-error.md
# spinel-bug: reports/2026-12-13-float-divmod-zero-check-order.md
begin
  p 1.0e300.divmod(1.0e-300)
rescue FloatDomainError
  puts "FloatDomainError"
rescue RangeError
  puts "RangeError"
end
begin
  p((0.0 / 0).divmod(0.0))
rescue ZeroDivisionError
  puts "ZeroDivisionError"
rescue FloatDomainError
  puts "FloatDomainError"
end
