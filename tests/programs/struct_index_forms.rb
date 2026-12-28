# Struct の `[]`・`[]=` を、*xs や &. と一緒に呼ぶ形と、dig に小数を渡す形（docs/decisions/2026-12-28-string-symbol-rest.md）
class Slot < Struct.new(:label, :size)
  def initialize(*xs) = super
  def label = super.to_s + "!"
end

def store(row, *args) = row.[]=(*args)

slot = Slot.new("a", 3)
store(slot, :size, 7)
p slot.label, slot[*[1]]
slot&.[]=(0, "b")
p slot&.[](:label), slot.dig(1.5), slot.dig(9.5)
class Scale
  def initialize(n); @n = n; end
  def **(k) = @n + k
end
p Scale.new(1) ** 2
