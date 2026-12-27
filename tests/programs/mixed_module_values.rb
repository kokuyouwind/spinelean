# include にも使うモジュールを、値としても使う（docs/decisions/2026-12-27-core-calls.md）
module Fragile
  def care = "care"
end

module Heavy; end

class Box; end

class Vase < Box
  include Fragile
end

class Safe < Box
  include Heavy
end

TRAITS = [Fragile, Heavy, Comparable]
boxes = [Box.new, Vase.new, Safe.new, 3]

p TRAITS, TRAITS.map(&:name)
boxes.each { |b| p TRAITS.select { |t| t === b } }
p boxes.map { |b| b.is_a?(Fragile) }
p boxes.count { |b| case b when Fragile, Heavy then true else false end }
p boxes.grep(TRAITS[1]).size
p Fragile.class, TRAITS.index(Heavy)
p Vase.include?(TRAITS[0]), Vase.include?(TRAITS[1])
p({ Fragile => 1, Heavy => 2 }[TRAITS[1]])
p boxes[1].care
