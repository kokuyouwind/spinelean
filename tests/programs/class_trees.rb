# ancestors・subclasses・include? が返す、クラスとモジュールの木（docs/decisions/2026-12-27-core-calls.md）
module Named
  def name = "named"
end

module Priced
  include Comparable
  def <=>(other) = price <=> other.price
end

class Item
  include Named
end

class Food < Item
  include Priced
  attr_reader :price
  def initialize(price) = @price = price
end

class Tool < Item; end

class SpoiledError < ArgumentError; end

p Food.ancestors.take(5)
p Food.ancestors - Object.ancestors
p Item.subclasses.map(&:name).sort
p Tool.subclasses
p SpoiledError.ancestors.include?(StandardError), SpoiledError.superclass
p Food.include?(Named), Tool.include?(Priced), Food.include?(Kernel)
p Food.included_modules.first(3)

def parents(k) = k.ancestors.map(&:to_s)
p parents(Food), parents(Priced)
p Food.new(3) > Food.new(2)
