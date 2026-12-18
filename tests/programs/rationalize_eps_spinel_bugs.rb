# rationalize(eps) で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-17-rationalize-eps.md
# CRuby は Float の両端 x - |eps| と x + |eps| の間で最も簡単な分数を返す。Spinel は Integer の eps を誤って扱い、
# eps が 0 のときは RangeError か SystemStackError、無限大・NaN の eps は FloatDomainError にならない
p 1.5.rationalize(10)
begin
  p 0.3.rationalize(0.0)
rescue RangeError
  puts "RangeError"
end
begin
  p 1.5.rationalize(Float::INFINITY)
rescue FloatDomainError
  puts "FloatDomainError"
end
begin
  p 1.5.rationalize(Float::NAN)
rescue FloatDomainError
  puts "FloatDomainError"
end
p 1.333.rationalize(0)
