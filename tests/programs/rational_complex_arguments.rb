# Rational() と Complex() に、数でない値や文字列を渡す（docs/decisions/2026-12-25-numeric-conversions.md）
def tried
  p yield
rescue ArgumentError, TypeError, ZeroDivisionError, FloatDomainError => e
  puts "#{e.class}: #{e.message}"
end

[:a, [1], { a: 1 }, true, nil, 3, 2.5, "3", "1/2.5", "x"].each do |x|
  tried { Rational(x) }
  tried { Rational(x, 2) }
  tried { Rational(2, x) }
  tried { Rational(x, 2, exception: false) }
end
tried { Rational(Float::NAN, :a) }
tried { Rational("x", Float::INFINITY, exception: false) }
tried { Rational("1/0") }
tried { Rational("1/0", exception: false) }

[:a, [1], true, nil, 3, 2.5, "3", "x"].each do |x|
  tried { Complex(x) }
  tried { Complex(x, 1) }
  tried { Complex(1, x) }
end
["1+2i", "2i", "-35", "1+i", "1+", ""].each { |x| tried { Complex(x) } }
tried { Complex(1, :a, exception: false) }
tried { Complex(:a, 1, exception: false) }
p Rational(Complex(1.5), 2), Rational(2, Complex(0.5))
begin
  Rational(Complex(Float::NAN), Float::INFINITY)
rescue FloatDomainError => e
  puts e.message
end
p Complex(Object.new, exception: false)
