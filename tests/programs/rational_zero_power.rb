# 分子が 0・1・-1 の Rational の累乗（指数の偶奇だけでは決まらない 0 を含む）
[Rational(0, 1), Rational(1, 1), Rational(-1, 1)].each do |r|
  [0, 1, 2, 3, 64, 101].each { |k| p r**k }
end
p 0r**(2**40)
begin
  p 0r**-2
rescue ZeroDivisionError => e
  p e.message
end
