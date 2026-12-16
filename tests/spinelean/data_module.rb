# Data・module のうち、spinelean の Ruby の外の形（bin/spinelean check の説明の確認）
module Util
  def self.twice(x)
    x * 2
  end

  def bump
    @n = 1
  end
end

Point = Data.define(:x, :with)

Rect = Data.define(:w, :h) do
  def to_h
    1
  end
end

def run
  u = Util.new
  r = Rect.new(h: 1, w: 2)
  r.with(r)
end

class Thing
  include Missing
end

Size = Data.define(:n) do
  include Util
end
