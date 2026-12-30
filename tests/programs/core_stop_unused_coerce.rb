# 値を使わない K.new だけのクラスの coerce は、sum の中では呼ばれない
class Unused
  def coerce(n) = [self, self]
  def +(o) = eval(ARGV[0])
end
Unused.new
p [1, 2].sum, [1, 2].sum(0.0), (1..3).sum { |x| x * 2 }
