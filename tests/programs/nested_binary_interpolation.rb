# 入れ子のクラスと名前のない Struct のあるファイルで、バイト列の文字列を式展開に入れる（docs/decisions/2026-12-30-hook-and-body-stops.md）
x = "\x01".b
y = "\xFF".b
p "#{x}!", "#{x}#{[1]}", "a#{y}"
begin
  p "é#{y}"
rescue Encoding::CompatibilityError => e
  p e.class
end

module Geometry
  class Rect
    attr_reader :w

    def initialize(w) = @w = w
  end
end

size = Struct.new(:w, :h)
p size.new(Geometry::Rect.new(2).w, 4)
puts "#{size.new(1, 2)}"
