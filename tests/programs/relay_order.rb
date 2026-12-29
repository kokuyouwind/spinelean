# ブロックなしの呼び出しが返す Enumerator を、値として運ぶ形（docs/decisions/2026-12-29-blockless-enumerable.md）。
# 2つのチームの走る順を `chain` でつなぎ、選ぶ・並べる・分ける Enumerator を後から回す

def running_order(first, second)
  first.chain(second).to_a
end

class Team
  include Enumerable

  def initialize(names)
    @names = names
  end

  def each
    return to_enum(:each) unless block_given?

    @names.each { |name| yield name }
    self
  end

  def pairs
    return to_enum(:pairs) unless block_given?

    @names.each_with_index { |name, i| yield name, i }
  end
end

red = Team.new(["ann", "bob", "cid"])
blue = ["dan", "eve"]
order = running_order(red, blue)
p order
p running_order([1, 2], [3])

# 選ぶ・並べる Enumerator を変数に入れ、番号と一緒に回す
picks = order.select
p picks
p picks.with_index { |name, i| i.even? }
p order.sort_by.with_index { |name, i| -i }
p red.group_by.with_index { |name, i| i % 2 }
p red.each_slice(2).to_a
p red.each.size, red.pairs.size
p red.pairs.to_a

# 1つずつ取り出す。終わりは StopIteration
one = blue.each
p one.next, one.next
begin
  one.next
rescue StopIteration => e
  p e.message
end
