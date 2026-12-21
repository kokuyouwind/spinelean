# known-diff: float-rational-int64
# Float#numerator・denominator: 分子が int64 に収まらない Float（1.0e20）の numerator は、CRuby では多倍長の分子を返すが、
# Spinel は分子を int64 で返すので RangeError。denominator は分子によらず 1 で、CRuby と同じ（3e1072e301 の Spinel）。
# 約分した分母が 2**63 以上の小さな Float（5.0e-324）の denominator は、CRuby は多倍長の分母、Spinel は RangeError。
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
y = -9.223372036854775808e18
p y.numerator
p y.denominator
t = 5.0e-324
p t.numerator
begin
  p t.denominator
rescue RangeError
  puts "RangeError"
end
