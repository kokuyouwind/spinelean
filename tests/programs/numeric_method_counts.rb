# 個数・位置・桁数に、Integer でない数や境目の値を渡す（docs/decisions/2026-12-26-numeric-methods.md）
def tried
  p yield
rescue ArgumentError, TypeError, RangeError, IndexError, FrozenError => e
  puts "#{e.class}: #{e.message}"
end

xs = [3, 1, 2]
[1.9, Rational(5, 2), Complex(2, 0), 2.0**70, nil, "1"].each do |n|
  tried { xs.first(n) }
  tried { xs.take(n) }
  tried { xs.drop(n) }
  tried { xs.rotate(n) }
end
tried { xs.max(1.9) }
tried { xs.combination(2.5).to_a }
tried { xs * 2.9 }
tried { "ab" * 2.9 }
tried { "abc".ljust(4.9, "-") }
xs.each_slice(2.5) { |s| p s }
xs.each_cons(Rational(5, 2)) { |s| p s }

tried { 10.digits(-1.5) }
tried { 10.digits(nil) }
tried { 3.to_s(Rational(5, 2)) }
tried { 3.to_s(2**70) }
tried { 5[1.9] }
tried { 5[0, 2.5] }
tried { 1.5.round(2**31) }
tried { 1.5.floor(2**64) }
tried { +"a" << -1 }
tried { +"a" << 2**64 }
