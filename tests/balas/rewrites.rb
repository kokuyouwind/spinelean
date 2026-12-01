# bin/balas が「BalasRuby の外」と知らせるときに出す書き換えの案（harness/balas_hints.rb）を、
# いまの BalasRuby で書いて確かめるプログラム（段階33）。make check の balas-smoke が bin/balas run で
# CRuby・Spinel・意味論（両モード）の一致を確かめる

xs = [3, 1, 4]

# s << t → s = s + t
s = "ab"
s = s + "c"
puts s

# x.nil?
puts xs[10] == nil

# 1.upto(3) → (1..3).each、5.downto(3) → while
(1..3).each { |i| puts i }
i = 5
while i >= 3
  puts i
  i -= 1
end

# s.each_char { ... } → s.chars.each { ... }（段階34 で chars が入った）
out = ""
"abc".chars.each { |ch| out = out + ch.upcase }
puts out

# xs.uniq → Hash のキー
def uniq(xs)
  h = {}
  xs.each { |x| h[x] = true }
  h.keys
end
p uniq([3, 1, 3, 2, 1])

# xs.index(v) → each_with_index
def index_of(xs, v)
  found = nil
  xs.each_with_index do |x, j|
    found = j if found == nil && x == v
  end
  found
end
puts index_of([5, 6, 7], 6)

# format → 式展開
v = 42
puts "v=#{v}"

# loop → while true と break
k = 0
while true
  k += 1
  break if k >= 3
end
puts k

# 定数 → 値を返すメソッド
def limit
  10
end
puts 3 < limit

# 多重代入 → 一時変数
def fib(n)
  a = 0
  b = 1
  n.times do
    t = a + b
    a = b
    b = t
  end
  a
end
puts fib(30)

# rescue → 先に if で調べる
def safe_div(a, b)
  if b == 0
    0
  else
    a / b
  end
end
puts safe_div(10, 2)
puts safe_div(1, 0)
