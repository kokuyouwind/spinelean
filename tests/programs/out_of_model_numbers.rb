# 数の組み込みのメソッド: 負の指数の累乗、Integer でない引数のシフト、Float を含む配列の count・sum
# （docs/decisions/2026-12-24-out-of-model.md）
def try(label)
  value = yield
  print label, ": "
  p value
rescue TypeError, ZeroDivisionError => e
  puts "#{label}: #{e.class} #{e.message}"
end

try("2 ** -3") { 2**-3 }
try("-2 ** -3") { (-2)**-3 }
try("1 ** -1") { 1**-1 }
try("-1 ** -3") { (-1)**-3 }
try("0 ** -1") { 0**-1 }
try("pow") { 10.pow(-2) }

try("shift by float") { 1 << 3.9 }
try("shift by negative float") { 64 >> -1.5 }
try("shift by nil") { 1 << nil }
try("shift by string") { 1 >> "2" }

p [1, 2.0, 1.0, 3].count(1)
p [1.5, 2.5, 1.5].count(1.5)
p [0.1, 0.2, 0.3].sum
p [1, 2, 3].sum(0.0)
try("sum of nil") { [1, nil].sum }

p (1..2.5).eql?(1..2.5)
p (1..2.5).eql?(1..2)
