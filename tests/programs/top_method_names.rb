# レシーバなしの呼び出しの行き先（docs/decisions/2026-12-04-receiverless-calls.md）で、読めるままの形。
# Struct は sum を持つが、self が main のところ（トップレベルの文と、そこからだけ呼ばれるトップレベルのメソッド）では
# トップレベルの sum を呼べる。クラスや Struct の本体からは、どのクラスも持たない名前のトップレベルのメソッドを呼べる
def sum(a, b)
  a + b
end

def twice_sum(a, b)
  sum(a, b) * 2
end

def scale(v, k)
  v * k
end

Point = Struct.new(:x, :y) do
  def scaled(k)
    scale(x, k) + scale(y, k)
  end
end

class Box
  def initialize(w)
    @w = w
  end

  def area
    scale(@w, @w)
  end
end

puts(sum(1, 2))
puts(twice_sum(3, 4))
puts(Point.new(1, 2).scaled(10))
puts(Box.new(5).area)
