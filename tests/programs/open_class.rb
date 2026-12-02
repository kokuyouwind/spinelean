# 段階40: 組み込みのクラス（Integer・Float・String）を開いてメソッドを足す形。
class Integer
  def double
    self * 2
  end

  def clamp_to(lo, hi)
    if self < lo
      lo
    elsif self > hi
      hi
    else
      self
    end
  end

  def digit_sum
    n = abs
    s = 0
    while n > 0
      s += n % 10
      n /= 10
    end
    s
  end
end

class Float
  def half
    self / 2
  end
end

class String
  def shout
    upcase + "!"
  end

  def twice
    self + self
  end
end

puts 5.double
puts 21.double.double
puts 15.clamp_to(0, 10)
puts(-3.clamp_to(0, 10))
puts 1234.digit_sum
puts(-99.digit_sum)
puts 3.0.half
puts "hi".shout
puts "ab".twice.shout
x = 7
puts x.double.to_s.twice
