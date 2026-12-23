# モジュールの中のクラスの仕様（docs/decisions/2026-12-23-module-rewrite.md）
module Geometry
  class Rect
    attr_reader :w, :h

    def initialize(w, h)
      @w = w
      @h = h
    end
  end

  def self.scale(r, k) = Rect.new(r.w * k, r.h * k)
end

# 開き直して足したメソッド
class Geometry::Rect
  def area = @w * @h
end

puts Geometry.scale(Geometry::Rect.new(2, 3), 10).area
