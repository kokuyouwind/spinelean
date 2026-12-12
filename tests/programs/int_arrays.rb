# Integer の配列を返すメソッドと gcd・lcm（docs/decisions/2026-12-13-int-arrays.md）
def show_error
  yield
rescue ZeroDivisionError => e
  puts "ZeroDivisionError: #{e.message}"
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue StandardError => e
  puts "StandardError: #{e.message}"
end

def square_digit_sum(n)
  s = 0
  n.digits.each { |d| s += d * d }
  s
end

p 1234.digits
p 255.digits(16)
p 0.digits
p 10.digits(1000)
p 1_000_000_007.digits(2).size
show_error { (-5).digits }
show_error { 5.digits(1) }
show_error { 5.digits(-2) }
puts square_digit_sum(1234)

p 7.divmod(2)
p((-7).divmod(2))
p 7.divmod(-2)
p 7.divmod(2.5)
p((-7).divmod(2.5))
p 1.divmod(0.1)
q, r = 17.divmod(5)
puts q * 5 + r
show_error { 7.divmod(0) }
show_error { 7.divmod(0.0) }
show_error { 7.divmod("a") }

p 1.coerce(2)
p 1.coerce(2.5)
show_error { 1.coerce(nil) }

p 12.gcd(18)
p((-12).gcd(18))
p 0.gcd(-7)
p 4.lcm(6)
p((-4).lcm(6))
p 0.lcm(5)
p 12.gcdlcm(18)
show_error { 12.gcd(1.5) }
show_error { 12.lcm(nil) }
