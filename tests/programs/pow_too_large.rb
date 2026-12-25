# 指数が大きすぎる累乗は ArgumentError、1・-1・0 の累乗は大きい指数でも値になる。ldexp の指数は int の範囲だけ
def try
  p yield
rescue ArgumentError, RangeError, ZeroDivisionError => e
  puts "#{e.class}: #{e.message}"
end

big = 2**70
try { 2**big }
try { 2**-big }
try { 1**big }
try { (-1)**(big + 1) }
try { 0**-big }
try { Math.ldexp(1.0, 2**31) }
try { Math.ldexp(1.0, -(2**31) - 1) }
try { Math.ldexp(1.0, big) }
try { Math.ldexp(1.5, 4) }
