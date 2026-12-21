# Spinel の builtins/integer.rb（2026.10.25、2814693f6）の Integer#gcd・lcm・gcdlcm を spinelean の Ruby に書き写したもの
# （3e1072e301 の gcd は先に絶対値をとらない形に変わった。そちらは int_gcd_open.rb）。
# Spinel 自身がこれらの定義を「受け手を第1引数にしたトップレベルの関数」に書き換えてコンパイルするのと同じ形で、
# self を第1引数 x にした（組み込みクラスを開く形 `class Integer` はまだ spinelean の Ruby にない）。本体はそのまま。
def int_gcd(x, other)
  if other.is_a?(Integer)
    a = x < 0 ? -x : x
    b = other < 0 ? -other : other
    while b != 0
      a, b = b, a % b
    end
    a
  else
    raise TypeError, "not an integer"
  end
end

def int_lcm(x, other)
  if other.is_a?(Integer)
    if x == 0 || other == 0
      0
    else
      g = int_gcd(x, other)
      a = x < 0 ? -x : x
      b = other < 0 ? -other : other
      (a / g) * b
    end
  else
    raise TypeError, "not an integer"
  end
end

def int_gcdlcm(x, other)
  if other.is_a?(Integer)
    [int_gcd(x, other), int_lcm(x, other)]
  else
    raise TypeError, "not an integer"
  end
end

puts int_gcd(12, 18)
puts int_gcd(-12, 18)
puts int_gcd(0, -7)
puts int_lcm(4, 6)
puts int_lcm(-4, 6)
puts int_lcm(0, 5)
p int_gcdlcm(12, 18)
begin
  int_gcd(12, 1.5)
rescue TypeError => e
  puts e.message
end
