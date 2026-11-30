# 段階3（値オブジェクト）の目標プログラム: 約分つきの分数のクラス。
# 定理は lean/SpinelSem/ObjectExamples.lean（足し算・掛け算の結果はいつも既約で、分母は正）。
def gcd(a, b)
  if b == 0
    a
  else
    gcd(b, a % b)
  end
end

def abs(x)
  if x < 0
    -x
  else
    x
  end
end

class Fraction
  attr_reader :num, :den

  def initialize(n, d)
    if d < 0
      n = -n
      d = -d
    end
    g = gcd(abs(n), d)
    @num = n / g
    @den = d / g
  end

  def add(other)
    Fraction.new(num * other.den + other.num * den, den * other.den)
  end

  def mul(other)
    Fraction.new(num * other.num, den * other.den)
  end

  def show
    "#{num}/#{den}"
  end
end

def harmonic(n)
  s = Fraction.new(0, 1)
  i = 1
  while i <= n
    s = s.add(Fraction.new(1, i))
    i = i + 1
  end
  s
end

puts Fraction.new(6, -4).show
puts Fraction.new(1, 2).add(Fraction.new(1, 3)).show
puts Fraction.new(2, 3).mul(Fraction.new(9, 4)).show
puts Fraction.new(0, -5).show
puts harmonic(10).show
