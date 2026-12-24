# 組み込みの to_s を定義し直すと、式展開・puts・join もその定義を呼ぶ（docs/decisions/2026-12-24-implicit-callers.md）
class NilClass
  def to_s = "-"
end

def cell(x) = "[#{x}]"

def row(x, y) = cell(x) + cell(y)

puts row("ab", nil)
puts row(12, "")
puts nil
puts ["a", nil, 3].join(",")
