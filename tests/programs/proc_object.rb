# Proc とオブジェクト（段階8）: インスタンス変数を読む Proc、&blk を受け取るインスタンスメソッド、self をとらえる Proc
class Acc
  attr_reader :total

  def initialize
    @total = 0
  end

  def adder
    proc { |v| @total = @total + v }
  end

  def each_twice(&blk)
    blk.call(@total)
    blk.call(@total + 1)
  end
end
acc = Acc.new
ad = acc.adder
ad.call(5)
ad.call(7)
puts acc.total
seen = 0
acc.each_twice { |v| seen = seen + v }
puts seen
acc.each_twice(&ad)
puts acc.total
