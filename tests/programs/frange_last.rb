# 段階102: 始まりが Integer で終わりが Float の Range の last(n)（docs/decisions/2026-12-05-frange-last-endless-index.md）
# 終わりが Integer でないので、CRuby の range_last は to_a の last(n) になる

# 1 から f（Float）までの Integer の、末尾の n 個
def tail(f, n)
  (1..f).last(n)
end

# 0 から f（Float、端を含まない）までの Integer の、末尾の n 個
def tail_ex(f, n)
  (0...f).last(n)
end

p tail(2.5, 1)
p tail(2.5, 2)
p tail(2.5, 5)
p tail(4.0, 3)
p tail(0.5, 2)
p tail_ex(3.0, 2)
p tail_ex(3.5, 0)
x = (-2..1.5).last(3)
p x
begin
  tail(2.5, -1)
rescue ArgumentError => e
  puts "error: #{e.message}"
end
