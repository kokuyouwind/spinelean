# モジュールに書いた `<=>` と inspect（docs/decisions/2026-12-24-implicit-conversions-2.md）
module Keyed
  def <=>(other) = key <=> other.key
  def inspect = "#<#{self.class} #{key}>"
end

class Card
  include Keyed
  attr_reader :key

  def initialize(key) = @key = key
end

class Joker < Card
  include Keyed

  def key = 99
end

class Named
  include Keyed
  attr_reader :key

  def initialize(key) = @key = key
  def inspect = "named"
end

p Card.new(1) <=> Card.new(2)
p [Card.new(3), Joker.new(0), Card.new(1)].sort
p Named.new(4), { a: Card.new(5) }
puts Card.new(6).inspect
p Named.new(7) <=> Card.new(7)
