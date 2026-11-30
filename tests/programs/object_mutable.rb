# 段階4: attr_accessor とインスタンス変数の再代入（ヒープに置くオブジェクト）
class Counter
  attr_accessor :count

  def initialize(count)
    @count = count
  end

  def inc
    @count = @count + 1
    self
  end
end

c1 = Counter.new(1)
c2 = c1
c2.count = 5
c1.inc.inc
puts c2.count
puts c1 == c2
puts c1 == Counter.new(7)
cs = [Counter.new(1), Counter.new(2)]
cs[0].inc
puts cs[0].count
puts cs.map { |c| c.count }[1]
