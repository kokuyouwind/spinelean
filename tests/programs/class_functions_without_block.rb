# `&b` を受け取るクラスの関数を、ブロックなしで、中身のわからない受け手から呼ぶ形
class Table
  def self.build(size, step = 1, &make)
    return [:empty, size, step] unless make

    (0...size).map { |i| make.call(i * step) }
  end
end

class Other
  def build(*xs) = [:other, xs]
end

[Table, Other.new].each { |t| p t.build(2) }
p Table.build(3) { |i| i + 1 }, Table.build(3, 2) { |i| i }
begin
  [Table, 0][0].build
rescue ArgumentError => e
  puts e.message
end

# 書き込みのメソッドを send で呼んで、キーワードを渡す形
class Slot
  attr_reader :v

  def v=(x)
    @v = [x]
  end
end

s = Slot.new
h = { a: 1 }
name = ["v="].first
s.send(name, **h, b: 2)
p s.v
s.public_send(name, 3)
p s.v
