# 省ける引数のある、モジュールの inspect（docs/decisions/2026-12-30-block-and-file-stops.md）

module Shown
  def inspect(depth = 1, more = depth + 1) = "#{self.class.name}/#{depth}/#{more}"
end
class Leaf
  include Shown
end
class Twig < Leaf; end

p Leaf.new, [Twig.new], { a: Leaf.new }
puts Leaf.new.inspect(4), Twig.new.inspect(1, 2)
begin
  Leaf.new.inspect(1, 2, 3)
rescue ArgumentError => e
  p e.message
end
