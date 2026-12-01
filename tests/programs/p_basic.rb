# 段階28: p（引数の inspect を1行ずつ出し、引数なしは nil、1つはその値、2つ以上は配列を返す）。docs/decisions/2026-12-01-p.md
def debug_sum(xs)
  total = 0
  xs.each do |x|
    total = p(total + x)
  end
  total
end

p 1
p(-5)
p "a\"b\\c\n#{1 + 1}\t#x"
p nil, true, false
p 2.5, -0.0, 1e20, 1.0 / 3
p 1..3, 0...4
p [1, [2, "s"], nil, 2.5]
p({1 => "x", "k" => [2, {3 => nil}]})
p []
p({})
x = p
puts x == nil
y = p 3, 4
puts y.length
puts y[0] + y[1]
z = p(7) + 1
puts z
a = [1, 2]
w = p a
w.push(3)
p a
a.push(a)
p a
puts debug_sum([1, 2, 3])
s = p("str")
puts s.length
h = {1 => 2}
p(h)[5] = 6
p h
