# known-diff: spinel-int64-overflow
# 段階3: インスタンスメソッドの中の整数のオーバーフロー（Spinel は RangeError、CRuby は多倍長）
class Box
  attr_reader :v

  def initialize(v)
    @v = v
  end

  def double
    Box.new(v * 2)
  end
end
b = Box.new(4611686018427387904)
puts b.v
puts b.double.v
