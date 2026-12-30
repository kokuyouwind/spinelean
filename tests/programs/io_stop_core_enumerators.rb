# 開き直した Integer の中の、組み込みのメソッドの to_enum
class Integer
  def ticks = to_enum(:times)
end
p 3.ticks.to_a, 4.ticks.map { |x| x * 2 }
