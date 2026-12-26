# 代入のメソッドを def で書いた属性への `counter.left += n`、大文字で始まる名前のメソッド、どこにもない名前の呼び出し。
# `counter.left += n` の値は、代入のメソッドが返す値ではなく、足した結果になる。
class SeatCounter
  def initialize(left) = @left = left

  def left = @left

  def left=(value)
    @left = value < 0 ? 0 : value
    :stored
  end

  def Integer(text) = "seat #{text}"

  def label = Integer("7")
end

def take(counter, n) = (counter.left -= n)

counter = SeatCounter.new(5)
p take(counter, 3), counter.left
p take(counter, 4), counter.left
p counter.label, Integer("7")

begin
  reserve(counter)
rescue NoMethodError => e
  puts e.message
end
