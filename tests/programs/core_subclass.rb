# Array・Hash を継承するクラスの initialize・インスタンス変数・クラスの関数・super。
# 読む前に、受け手を引数にとる関数に書き換える（harness/source_rewrite_core_subclass.rb）。
class Stack < Array
  attr_reader :limit

  def initialize(limit)
    super()
    @limit = limit
  end

  def self.of(limit, first)
    s = new(limit)
    s.push(first)
    s
  end

  def push(x)
    return self if size >= @limit
    super(x)
  end

  def room
    @limit - size
  end
end

class Tally < Hash
  def initialize
    super(0)
  end

  def add(key)
    self[key] += 1
    self
  end
end

s = Stack.of(2, 10)
s.push(20)
s.push(30)
puts s.size
puts s.limit
puts s.room
puts s.sum
puts s.is_a?(Array)

t = Tally.new
t.add("a").add("b").add("a")
puts t["a"]
puts t["zzz"]
puts t.size
