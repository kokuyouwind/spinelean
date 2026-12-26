# Struct を継承したクラスのメソッドは、後で作る構造体のメンバーを呼ぶ（docs/decisions/2026-12-27-argument-forms.md）
class Row < Struct
  def total = width + height

  def tag(*r, k: 0) = [width, r, k]
end

# 同じ名前のメソッドを持つ、関係のないクラス
class Screen
  def width = 80
  def height = 25
end

Cell = Row.new(:width, :height)
c = Cell.new(3, 4)
p c.total
p c.tag(1, k: 2)
p Screen.new.width
