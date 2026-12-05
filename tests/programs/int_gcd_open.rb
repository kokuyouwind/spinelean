# Spinel の builtins/integer.rb（2026.10.25、2814693f6）の Integer#gcd・lcm・gcdlcm を、組み込みクラスを開く形のまま
# spinelean の Ruby に書き写したもの（段階40）。本体は Spinel のファイルと同じ（長いコメントだけ省いた）。
# 段階39 の int_gcd.rb は、同じ本体を受け手を第1引数にしたトップレベルのメソッドに書き換えた版。
class Integer
  def gcd(other)
    if other.is_a?(Integer)
      a = self < 0 ? -self : self
      b = other < 0 ? -other : other
      while b != 0
        a, b = b, a % b
      end
      a
    else
      raise TypeError, "not an integer"
    end
  end

  def lcm(other)
    if other.is_a?(Integer)
      if self == 0 || other == 0
        0
      else
        g = gcd(other)
        a = self < 0 ? -self : self
        b = other < 0 ? -other : other
        (a / g) * b
      end
    else
      raise TypeError, "not an integer"
    end
  end

  def gcdlcm(other)
    if other.is_a?(Integer)
      [gcd(other), lcm(other)]
    else
      raise TypeError, "not an integer"
    end
  end
end

puts 12.gcd(18)
puts(-12.gcd(18))
puts 0.gcd(-7)
puts 4.lcm(6)
puts(-4.lcm(6))
puts 0.lcm(5)
p 12.gcdlcm(18)
begin
  12.gcd(1.5)
rescue TypeError => e
  puts e.message
end
