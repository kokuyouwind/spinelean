# `define_method` を def にする書き換え（docs/decisions/2026-12-24-define-method.md）
class Clamp
  low = 2
  define_method(:raise_to) { |a, b = low| next b if a < b; a }
  define_method("early") do |a|
    # } のあるコメント
    return :small if a < 3
    [1, 2].each { |x| return x * a if x == 2 }
    :never
  end
  %i[up down].each { |n| define_method("#{n}_name") { n.to_s } }
  [[:one, 1], [:two, 2]].each do |n, v|
    define_method(n) { v + 2 }
    define_method("#{n}?") { v == 2 }
  end
  step = ->(a) { a + low }
  define_method(:stepped, step)
  define_singleton_method(:kind) { "clamp" }
end

c = Clamp.new
p c.raise_to(1), c.raise_to(5), c.raise_to(5, 9)
p c.early(1), c.early(4)
p c.up_name, c.down_name, c.one, c.two, c.one?, c.two?, c.stepped(3), Clamp.kind
