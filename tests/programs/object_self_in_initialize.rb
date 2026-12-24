# `initialize` の中で self を使う形（docs/decisions/2026-12-24-heap-objects.md）: 自分のメソッド、proc、継承した先、`equal?`
class Options
  attr_reader :flags
  def initialize(args)
    @flags = []
    args.each { |a| add(a) }
    check
  end

  def add(a)
    @flags << a
  end

  def check
    raise ArgumentError, "duplicate" unless @flags.uniq.size == @flags.size
  end
end

p Options.new(["-a", "-b"]).flags
begin
  Options.new(["-a", "-a"])
rescue ArgumentError => e
  puts e.message
end

# proc を持つオブジェクト
class Table
  def initialize
    @ops = { add: ->(a, b) { a + b }, sub: ->(a, b) { shift(a) - b } }
  end

  def shift(a) = a + 10

  def run(op, a, b) = @ops[op].call(a, b)
end
t = Table.new
p t.run(:add, 1, 2), t.run(:sub, 1, 2)

# 継承した先の `initialize` は、上のクラスのものを呼ばない
class Slot
  def fill(v)
    @value = v
    self
  end
end

class Named < Slot
  attr_reader :name, :value
  def initialize(name) = @name = name
end
p Named.new("n").fill(5).value

class Leaf
  attr_reader :owner
  def initialize = @owner = self
end
leaf = Leaf.new
p leaf.owner.equal?(leaf), leaf.equal?(Leaf.new), leaf == leaf, leaf != Leaf.new
