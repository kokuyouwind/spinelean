# 高さを省くと、自分のメソッドで幅から決める（docs/decisions/2026-12-24-value-ops.md。定理は lean/SpinelSem/Specs/DefaultHeight.lean）
class Rect
  def initialize(w, h = double(w))
    @w = w
    @h = h
  end
  def double(n) = n * 2
  def area = @w * @h
end
def square_pair(w) = Rect.new(w).area
def plain_area(w, h) = Rect.new(w, h).area
p square_pair(3), plain_area(3, 4), square_pair(0)
