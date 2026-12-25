# 数や nil に、数でない値や Rational・Complex を渡す（docs/decisions/2026-12-25-numeric-edges.md）
def tried
  p yield
rescue ArgumentError, TypeError, NoMethodError, ZeroDivisionError => e
  puts "#{e.class}: #{e.message}"
end

[nil, "a", :a, [1], true, Rational(5, 2), 2].each { |x| p 2.5 <=> x }
p 1 <=> Complex(1, 0), 1 <=> Complex(1, 2)
p 7.ceildiv(Rational(3, 2)), -7.ceildiv(Rational(3, 2))
tried { Rational(5, 2).floor(nil) }
tried { Rational(5, 2).round("1") }
tried { 2.5.floor("1") }

[nil, true, "1", :a, [1], { a: 1 }, 1..2].each do |x|
  tried { 1.step(3, x) { |i| p i } }
  tried { 1.0.step(x, 1.5) { |i| break i } } unless x.nil?
  tried { 1.step(x) { |i| break i } } unless x.nil?
end

p nil.dup, true.clone, nil.nil?
tried { nil.to_s(1) }
tried { "ab".each_slice(2) { |x| p x } }
