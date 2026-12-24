# 書いていない名前 perimeter に method_missing で答える長方形（docs/decisions/2026-12-24-method-table.md）。
# 仕様は lean/SpinelSem/Specs/RectPerimeter.lean

class Rect
  def initialize(width, height)
    @width = width
    @height = height
  end

  def area = @width * @height

  def method_missing(name, *args)
    if name == :perimeter
      (@width + @height) * 2
    else
      super
    end
  end

  def respond_to_missing?(name, include_private = false) = name == :perimeter || super
end

r = Rect.new(3, 4)
p r.area, r.perimeter
p r.respond_to?(:perimeter), r.respond_to?(:volume)
begin
  r.volume
rescue NoMethodError => e
  puts e.message
end
