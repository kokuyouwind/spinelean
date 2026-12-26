# 自作の with_index の値に to_ary があると、値を2つずつ渡す Enumerator か決まらないので読まない（docs/decisions/2026-12-25-class-value-calls.md）
class W
  def to_ary = [7, 8]
end
class Feed
  def with_index = [W.new]
end
p Feed.new.with_index.map { |a, b| b }
p [W.new].each.with_index.map { |a, b| b }
