# to_a が nil を返しても、その中の出力と書き換えは残る（Array() は値1つの配列にする）
class Counter
  attr_reader :count

  def initialize
    @count = 0
  end

  def to_a
    @count += 1
    puts "to_a #{@count}"
    nil
  end
end

c = Counter.new
p Array(c).size
p c.count
p Array(c).size
p c.count
