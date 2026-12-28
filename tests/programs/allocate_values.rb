# 値にしたクラスの allocate（docs/decisions/2026-12-28-late-calls.md）
class Card
  attr_reader :rank

  def initialize(rank) = @rank = rank
  def blank = self.class.allocate
end

class Joker < Card
  def initialize = super(99)
end

def make(k)
  o = k.allocate
  puts "#{o.class}"
  o
rescue TypeError => e
  puts "TypeError: #{e.message}"
end

[Card, Joker].each { |k| p make(k).rank }
p Joker.new.blank.rank, Joker.new.rank
[Integer, NilClass, Symbol, Array, Hash].each { |k| make(k) }
p [Array, Card][0].allocate, 2.5.class.name
