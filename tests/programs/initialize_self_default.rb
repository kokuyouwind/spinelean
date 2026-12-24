# self を読む initialize の既定値（docs/decisions/2026-12-24-value-ops.md）
class Rect
  attr_reader :w, :h, :tag
  def initialize(w, h = double(w), tag = label(h))
    @w = w
    @h = h
    @tag = tag
  end
  def double(n) = n * 2
  def label(n) = "h#{n}"
  def area = @w * @h
end
p Rect.new(3).area, Rect.new(3, 4).area, Rect.new(3).tag, Rect.new(3, nil, 1).h, Rect.new(1, 2, :t).tag
class Named < Rect
  def label(n) = "named"
end
p Named.new(5).tag
