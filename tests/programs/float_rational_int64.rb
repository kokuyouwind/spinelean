# known-diff: float-rational-int64
# Float#numerator・denominator: 分子が int64 に収まらない Float（1.0e20）は、CRuby では多倍長の分子と分母 1 を返すが、
# Spinel は分数を int64 で作るので numerator も denominator も RangeError。
# 下書き: reports/2026-12-13-float-rational-int64.md
x = 1.0e20
begin
  p x.denominator
rescue RangeError
  puts "RangeError"
end
begin
  p x.numerator
rescue RangeError
  puts "RangeError"
end
