# モジュールの中のクラスと、名前のない Struct の表示（docs/decisions/2026-12-28-definition-names.md）
module Geometry
  class Rect
    attr_reader :w

    def initialize(w) = @w = w
  end
end

size = Struct.new(:w, :h)
p size.new(Geometry::Rect.new(2).w, 4)
puts "#{size.new(1, 2)}"
p Geometry::Rect.new(3).class
