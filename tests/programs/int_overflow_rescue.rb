# known-diff: spinel-int64-overflow
# 64ビットを超える計算は、CRuby では多倍長の整数、Spinel では RangeError になる。rescue と ensure の中を通る順も変わる
def add(a, b)
  puts "add"
  a + b
rescue RangeError => e
  puts e.class
  0
ensure
  puts "done"
end

def scale(a, k)
  a * k
ensure
  puts "scale"
end

p add(9223372036854775807, 1)
p add(1, 2)
r =
  begin
    scale(4611686018427387904, 2)
  rescue StandardError => e
    e.class
  end
p r
p Rational(4611686018427387905, 3) * Rational(1, 7)
x =
  begin
    Rational(9223372036854775807, 2) * Rational(3, 5)
  rescue RangeError => e
    e.message
  end
p x
