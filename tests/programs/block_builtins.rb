# 段階35: Integer の upto・downto、String の each_char、Array の each_slice。docs/decisions/2026-12-02-block-builtins.md
r = 1.upto(4) { |i| puts i }
p r
r = 5.downto(3) { |i| puts i }
p r
p 3.upto(1) { |i| puts i }
p 1.downto(3) { |i| puts i }
p 2.upto(2) { |i| puts i * 10 }
p(-2.upto(1) { |i| puts i })

# next・break・外の変数への代入
s = 0
1.upto(10) do |i|
  next if i.even?
  s += i
end
puts s
x = 1.upto(10) { |i| break i * 100 if i == 3 }
p x
y = 10.downto(1) { |i| break i if i % 4 == 0 }
p y

# 終わりは呼んだときに決まる。ブロックの中で終わりの変数を書き換えると Spinel だけ回数が変わる（spinel_bug_upto_limit.rb）ので、ここでは書き換えない
t = "abc".each_char { |c| puts c.upcase }
p t
"".each_char { |c| puts c }
out = ""
"Hello World".each_char { |c| out = c + out unless c == " " }
puts out
z = "abcdef".each_char { |c| break c if c == "d" }
p z

ys = [1, 2, 3, 4, 5]
w = ys.each_slice(2) { |sl| p sl }
p w
ys.each_slice(5) { |sl| p sl.sum }
ys.each_slice(7) { |sl| p sl }
[].each_slice(3) { |sl| p sl }
# 渡される配列は毎回新しい（書き換えても受け手は変わらない）
ys.each_slice(2) { |sl| sl << 9 }
p ys
# ブロックの中で受け手に足すと、その後の切れ目に入る
zs = [1, 2, 3]
zs.each_slice(2) { |sl| zs << 0 if zs.size < 6; p sl }
p zs
q = ys.each_slice(2) { |sl| break sl.first if sl.include?(3) }
p q
total = 0
[[1, 2], [3]].each_slice(1) { |sl| total += sl.first.sum }
puts total
