# 段階4（ヒープ・Array・ブロック）の目標プログラム: 配列を中に持つスタックのクラス。
# push / pop / peek はリストの末尾への追加・取り出しと同じ。定理は lean/SpinelSem/HeapExamples.lean。
class Stack
  attr_reader :size

  def initialize
    @items = []
    @size = 0
  end

  def push(x)
    @items.push(x)
    @size = @size + 1
    self
  end

  def pop
    if @size == 0
      nil
    else
      @size = @size - 1
      @items.pop
    end
  end

  def peek
    if @size == 0
      nil
    else
      @items[@size - 1]
    end
  end

  def empty?
    @size == 0
  end

  def sum
    t = 0
    @items.each { |x| t = t + x }
    t
  end
end

s = Stack.new
s.push(1)
s.push(2).push(3)
puts s.size
puts s.sum
puts s.pop
puts s.peek
t = s
t.push(10)
puts s.peek
puts s.pop
puts s.pop
puts s.pop
puts s.empty?
puts s.pop == nil
