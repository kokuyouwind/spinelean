# Integer の divmod・digits で CRuby と Spinel が違う形（意味論は CRuby に合わせる。docs/decisions/2026-12-13-int-arrays.md）
# spinel-bug: reports/2026-12-13-int-divmod-nan-range-error.md
# spinel-bug: reports/2026-12-13-int-digits-check-order.md
begin
  p 7.divmod(0.0 / 0)
rescue FloatDomainError
  puts "FloatDomainError"
rescue RangeError
  puts "RangeError"
end
begin
  p((-5).digits(1))
rescue ArgumentError
  puts "ArgumentError"
rescue StandardError
  puts "StandardError"
end
