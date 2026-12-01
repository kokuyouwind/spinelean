# bin/balas が「BalasRuby の外」と知らせるときに出す書き換えの案（harness/balas_hints.rb）を、
# いまの BalasRuby で書いて確かめるプログラム（段階33）。make check の balas-smoke が bin/balas run で
# CRuby・Spinel・意味論（両モード）の一致を確かめる

# xs << v → xs.push(v)
xs = [3, 1, 4]
xs.push(1)
puts xs.length

# s << t → s = s + t
s = "ab"
s = s + "c"
puts s

# n.even? / n.odd? / n.zero? / n.abs / x.nil?
n = -7
puts n % 2 == 0
puts n % 2 == 1
puts n == 0
puts n < 0 ? -n : n
puts xs[10] == nil

# 1.upto(3) → (1..3).each、5.downto(3) → while
(1..3).each { |i| puts i }
i = 5
while i >= 3
  puts i
  i -= 1
end

# s.each_char / s.chars → while と s[i]、s.reverse → 後ろから足す
def reverse_str(s)
  out = ""
  i = s.length - 1
  while i >= 0
    out = out + s[i]
    i -= 1
  end
  out
end
puts reverse_str("hello")

# xs.reverse → push で後ろから
def reverse_arr(xs)
  ys = []
  i = xs.length - 1
  while i >= 0
    ys.push(xs[i])
    i -= 1
  end
  ys
end
p reverse_arr([1, 2, 3])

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

# each_with_object → each と外の変数、join → each で足す
def join_with(xs, sep)
  out = ""
  xs.each_with_index do |x, j|
    out = out + sep if j > 0
    out = out + x.to_s
  end
  out
end
puts join_with([1, 2, 3], "-")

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

# 配列の first / last / empty? / include?、String の empty?（意味論の対象外のときに check が出す案）
ys = [4, 5, 6]
puts ys[0]
puts ys[-1]
puts ys.length == 0
puts ys.count(5) > 0
puts "".length == 0
