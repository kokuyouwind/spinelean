# 段階47: Float の step（CRuby の ruby_float_step。回数を先に計算し、i 回目は i * unit + beg、終わりを越えたら終わりの値）
def collect_step(b, e, s)
  a = []
  r = b.step(e, s) { |x| a << x }
  [a, r]
end

p collect_step(1.0, 2.0, 0.5)
p collect_step(1, 2.0, 0.5)
p collect_step(0.1, 1.0, 0.1)
p collect_step(1.0, 1.3, 0.1)
p collect_step(1.0, 0.0, -0.25)
p collect_step(2.0, 1.0, 0.5)
p collect_step(1.0, 2.0, 1.0 / 0.0)
p collect_step(1.0, 0.0 / 0.0, 1.0)
1.0.step(3) { |x| p x }
x = 1.step(3.0) { |i| p i }
p x
(1..2).step(0.5) { |v| p v }
(0...1).step(0.25) { |v| p v }
p((1..2).step(0.5) { })
total = 0.0
0.0.step(1.0, 0.1) { |v| total += v }
p total
p(0.5.step(9.0, 0.5) { |v| break v * 10 if v > 2.2 })
begin
  1.0.step(2.0, 0.0) { |v| p v }
rescue ArgumentError => e
  puts e.message
end
