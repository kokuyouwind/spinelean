# Struct の `each`・`each_pair`・`select` の Enumerator の `size` は、`size` というメンバーでなく、メンバーの数
# （docs/decisions/2026-12-29-blockless-enumerable.md）
Box = Struct.new(:size, :label)

class Crate < Struct.new(:width, :height)
  def size = 70
end

box = Box.new(99, "tea")
p box.each.size, box.each_pair.size, box.select.size
p box.select { |x| x == 99 }, box.filter { false }
crate = Crate.new(2, 3)
p crate.size, crate.each.size, crate.each_pair.size
