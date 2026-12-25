# while の中で増える変数を、Spinel は Bignum の型にする。階乗・フィボナッチ・256 進の組み立てが 64 ビットを超えても、CRuby と同じ値になる
class Digits
  def self.join(s)
    x = 0
    i = 0
    while i < s.bytesize
      x = x * 256 + s.getbyte(i)
      i += 1
    end
    x
  end
end

def factorial(n)
  r = 1
  i = 1
  while i <= n
    r *= i
    i += 1
  end
  r
end

def fib(n)
  a = 0
  b = 1
  i = 0
  while i < n
    c = a + b
    a = b
    b = c
    i += 1
  end
  a
end

p factorial(25)
p factorial(25) / factorial(24)
p factorial(3) + 1
p fib(120)
p Digits.join("spinelean")
p Digits.join("ab")
p "\xFF\xFE\xFD\xFC\xFB\xFA\xF9\xF8".b.unpack("Q>Q<")
p [18446744073709551615].pack("Q").bytes
