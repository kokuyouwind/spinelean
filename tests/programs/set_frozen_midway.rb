# known-diff: set-frozen-midway（途中で凍結された Set への書き換えを、CRuby はそのまま行い、Spinel の set.rb は add のたびに凍結を調べる）
# Set を書き換えるメソッドの途中（引数の each・ブロックの中）で、受け手を凍結する（docs/decisions/2026-12-27-set-frozen-midway.md）
require "set"

class Freezing
  include Enumerable
  def initialize(set, *xs)
    @set = set
    @xs = xs
  end

  # 1つ渡した後（なければ始め）に凍結する
  def each
    @set.freeze if @xs.empty?
    @xs.each_with_index do |x, i|
      yield x
      @set.freeze if i == 0
    end
    self
  end
end

def show(set)
  yield
  puts "ok"
rescue => e
  puts e.class, e.message
ensure
  p set, set.frozen?
end

t = Set[1, 2]
show(t) { t.merge(Freezing.new(t), [9]) }
t = Set[1, 2]
show(t) { t.merge([4], Freezing.new(t), Set[9], 2..3) }
t = Set[1, 2]
show(t) { t.merge(Freezing.new(t), []) }
t = Set[1, 2]
show(t) { t.merge(Freezing.new(t, 5, 6), Freezing.new(t, 7)) }
t = Set[1, 2]
show(t) { t.merge(Freezing.new(t)) }
t = Set[1, 2]
show(t) { t.merge(Freezing.new(t), 3) }
t = Set[1, 2]
show(t) { t.replace(Freezing.new(t, 5, 6)) }
t = Set[1, 2]
show(t) { t.replace(Freezing.new(t)) }
t = Set[1, 2, 3]
show(t) { t.subtract(Freezing.new(t, 1, 8, 2)) }
t = Set[1, 2, 3]
show(t) { t.subtract(Freezing.new(t, 1)) }
t = Set["a", "b"].compare_by_identity
show(t) { t.merge(Freezing.new(t), ["a"]) }
p t.compare_by_identity?, t.size
t = Set[1, 2, 3]
show(t) { p t.delete_if { |x| t.freeze if x == 2; x > 1 } }
t = Set[1, 2, 3]
show(t) { p t.select! { |x| t.freeze if x == 1; x == 2 } }
t = Set[1, 2, 3]
show(t) { p t.map! { |x| t.freeze if x == 2; x * 2 } }
begin
  t << 1
rescue => e
  p e.class
end
