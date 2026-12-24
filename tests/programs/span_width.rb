# 自分のメソッドを `initialize` から呼んで、2つの端の間の長さを覚えるクラス
class Span
  attr_reader :low, :high, :width

  def initialize(low, high)
    @low = low
    @high = high
    @width = distance
  end

  def distance
    if @high < @low
      @low - @high
    else
      @high - @low
    end
  end
end

p Span.new(5, 2).width
p Span.new(1, 9).width
