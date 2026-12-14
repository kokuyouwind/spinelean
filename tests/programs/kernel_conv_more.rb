# Float の文字列・String#to_f、exception: false、変換のメソッドを定義したユーザーのオブジェクト
# （docs/decisions/2026-12-14-kernel-conversions-more.md）
def tf(s)
  p(Float(s))
rescue ArgumentError => e
  puts e.message
end

["1.5", " -2.5e3 ", "1_000.25", ".5", "1.", "1e", "0x1A", "0x1.8p1", "1__0", "abc", "", "1e400", "-0", "\t7\n"].each do |s|
  tf(s)
  p s.to_f
end
p "12abc".to_f, "1_5.5x".to_f, "0x10".to_f, "  -3.25e-2 ".to_f

# ユーザーのクラスに定義できる変換のメソッドは to_i・to_f・to_a
class Meters
  def initialize(n)
    @n = n
  end

  def to_i
    @n
  end

  def to_a
    [@n, "m"]
  end
end

class Ratio
  def to_f
    0.75
  end
end

class Plain
end

def t
  p(yield)
rescue TypeError => e
  puts "TypeError: " + e.message
end

m = Meters.new(3)
t { Integer(m) }
t { Array(m) }
t { Float(Ratio.new) }
t { Integer(Plain.new) }
t { Float(Plain.new) }
t { Array(Plain.new).size }
t { Integer(Plain.new, exception: false) }
t { Float(Plain.new, exception: false) }
t { Integer("12x", exception: false) }
t { Integer("0b101", exception: false) }
t { Float("2.5", exception: false) }
t { Float("2.5.5", exception: false) }
t { Integer(nil, exception: false) }
