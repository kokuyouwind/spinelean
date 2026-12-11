# Integer のビット演算（&・|・^・<<・>>・[]・bit_length・allbits?・anybits?・nobits?）と、
# ビット演算の複合代入（&=・|=・^=・<<=・>>=）。docs/decisions/2026-12-11-int-bits.md

# x を 2 の k 乗倍する（k >= 0）
def mul_pow2(x, k)
  x << k
end

# x を 2 の k 乗で割って切り捨てる（負の数は小さい方へ）
def div_pow2(x, k)
  x >> k
end

# 下の k 桁を取り出す（負の数でも 2 の k 乗での余り）
def low_bits(x, k)
  x & ((1 << k) - 1)
end

# 一時変数を使わずに2つの値を入れ替える
def xor_swap(a, b)
  a ^= b
  b ^= a
  a ^= b
  [a, b]
end

# 0 以上の x を書くのに要るビットの数
def bit_width(x)
  x.bit_length
end

[0, 1, 5, -1, -12, 255, -256].each do |x|
  p x.bit_length
  p x & 6
  p x | 6
  p x ^ 6
  p x << 3
  p x >> 1
  p x[0]
  p x[2]
  p x[100]
end
p 12.allbits?(8)
p 12.allbits?(9)
p 12.anybits?(3)
p 12.anybits?(6)
p 12.nobits?(3)
p 12.nobits?(4)
p 5 << -1
p 5 >> -2
p 5[-1]
p mul_pow2(3, 4)
p mul_pow2(-3, 0)
p div_pow2(-7, 1)
p div_pow2(7, 2)
p low_bits(-1, 3)
p low_bits(29, 4)
p xor_swap(6, -9)
p bit_width(1000)
x = 5
x <<= 3
x |= 3
x &= 30
x ^= 7
x >>= 1
p x
begin
  p 5 & nil
rescue TypeError
  puts "TypeError"
end
