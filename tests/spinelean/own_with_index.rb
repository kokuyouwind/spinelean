# 自作の with_index の値に to_ary があると、ブロックに渡る値の数が決まらないので、そこで止まる（docs/decisions/2026-12-29-implicit-names.md）
class W
  def to_ary = [7, 8]
end
class Feed
  def with_index = [W.new]
end
p Feed.new.with_index.map { |a, b| b }
p [W.new].each.with_index.map { |a, b| b }
