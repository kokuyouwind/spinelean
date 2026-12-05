# 段階41: Struct と retry のうち、spinelean の Ruby の外の形（bin/spinelean check の説明の確認）
Point = Struct.new(:x, :size)

Pair = Struct.new(:a, :b) do
  def total
    @a + @b
  end

  def to_s
    "pair"
  end
end

class Triple < Pair
end

def make
  Struct.new(:z)
end

def once
  begin
    1 / 0
  rescue ZeroDivisionError
    [1].each do |i|
      retry
    end
  end
end
