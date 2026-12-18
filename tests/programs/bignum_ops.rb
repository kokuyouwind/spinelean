# int64 の外の整数（Bignum）の演算（docs/decisions/2026-12-18-bignum.md）。Spinel は int64 の外のリテラルと、
# リテラルどうしの `**`・`<<` のうち int64 に収まらないものを Bignum にし、それを含む演算を CRuby と同じく多倍長で計算する
a = 2 ** 100
b = 3 ** 50
c = 12345678901234567890
p a
p b
p c + 1
p a + b
p a - b
p b - a
p a * b
p a / b
p a % b
p((-a) / 7)
p((-a) % 7)
p a.divmod(1000)
p a ** 2
p a << 3
p a >> 90
p a & 0xffff
p a | 1
p a ^ c
p ~a
p(-a)
p((-a).abs)
p a == 2 ** 100
p a < b
p a <=> c
p a.to_s(16)
p a.digits.size
p a.bit_length
p a.even?
p c.odd?
p a.succ
p a.pow(3, 1000)
p a.gcd(c)
p a.to_f
p a + 1.5
p [a, b, c].max
p [a, 1, c].sum
p [b, a, c].sort
puts "#{a}"
p a / a
p a - a + 9223372036854775807
p 1 << 64
p 10 ** 20 + 1
p(-2 ** 64)
