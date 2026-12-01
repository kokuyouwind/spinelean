# 段階20: each_with_index（配列・Range）。docs/decisions/2026-12-01-each-with-index.md
a = [10, 20, 30]
r = a.each_with_index { |x, i| puts x + i }
puts r.length
s = 0
(3..6).each_with_index { |x, i| s += x * i }
puts s
t = (1...4).each_with_index { |x, i| puts i }
puts t
# ブロックの中で配列を伸ばすと、伸ばした要素も回る（each と同じく毎回いまの長さを読む）
b = [1, 2]
b.each_with_index { |x, i| b.push(x * 10) if i < 3 }
puts b.length
puts b[4]
# 縮めると早く終わる
c = [1, 2, 3]
c.each_with_index { |x, i| c.pop if i == 0 }
puts c.length
# break の値が each_with_index の値になる。next はその回を飛ばす
v = [5, 6, 7].each_with_index { |x, i| break x * 100 if i == 1 }
puts v
[4, 5].each_with_index { |x, i| next if i == 0; puts x }
# 空の配列・空の Range はブロックを呼ばない
puts [].each_with_index { |x, i| puts 99 }.length
puts (5..4).each_with_index { |x, i| puts 99 }
# ブロックの引数はブロックの外の変数を変えない
x = 7
i = 8
[1].each_with_index { |x, i| puts x + i }
puts x
puts i
# 要素と添字の Hash
h = {}
["a", "b", "a"].each_with_index { |w, j| h[w] = j }
puts h["a"]
puts h.size
