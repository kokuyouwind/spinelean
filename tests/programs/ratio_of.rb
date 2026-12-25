# 分子・分母が 2^31 を越えてもよい分数（docs/decisions/2026-12-24-rational-operands.md）
def ratio_of(n, whole)
  Rational(n, whole)
end

p ratio_of(6, 4)
p ratio_of(3, -9)
p ratio_of(9000000000, 6000000000)
begin
  ratio_of(1, 0)
rescue ZeroDivisionError => e
  puts e.message
end
