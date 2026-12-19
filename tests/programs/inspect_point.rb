# p でユーザーのクラスのオブジェクトを書く（docs/decisions/2026-12-19-user-inspect.md）。
# Point は inspect を上書きし、Cell は既定の Object#inspect（#<Cell:0x… @v=5, @next=nil>）で書く。
# アドレスは実行ごとに変わるので、差分テストは16桁を決まった文字列に置き換えてから比べる。
# 仕様の証明は lean/SpinelSem/Specs/InspectPoint.lean
class Point
  def initialize(x, y)
    @x = x
    @y = y
  end

  def inspect
    "(#{@x}, #{@y})"
  end
end

class Cell
  def initialize(v)
    @v = v
    @next = nil
  end
end

def show(x, y)
  p Point.new(x, y)
end

def show_cell(v)
  p Cell.new(v)
end

show(1, 2)
show(-3, 40)
show_cell(5)
p [Point.new(0, 7), Cell.new(:a)]
