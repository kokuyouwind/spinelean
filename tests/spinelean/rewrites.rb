# bin/spinelean が「spinelean の Ruby の外」と知らせるときに出す書き換えの案（harness/spinelean_hints.rb）を、
# いまの spinelean の Ruby で書いて確かめるプログラム（段階33）。make check の spinelean-smoke が bin/spinelean run で
# CRuby・Spinel・意味論（両モード）の一致を確かめる

xs = [3, 1, 4]

# s << t → s = s + t
s = "ab"
s = s + "c"
puts s

# x.nil?
puts xs[10] == nil

# 1.step(9, 3) → while（段階35 で upto・downto・each_char が入ったので、その案は外した）
i = 1
while i <= 9
  puts i
  i += 3
end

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

# 段階39: 引数なしの raise（投げ直し）→ rescue => e で受けて raise e
def check(n)
  begin
    raise ArgumentError, "negative" if n < 0
    n
  rescue ArgumentError => e
    puts "log: #{e.message}"
    raise e
  end
end
begin
  check(-1)
rescue ArgumentError => e
  puts e.message
end

# 段階39: 自分で定義した例外クラス → 組み込みの例外クラスとメッセージ
begin
  raise ArgumentError, "invalid input"
rescue ArgumentError => e
  puts e.message
end

# 段階38: 多重代入の値を使う → 次の行に返したい値を書く
def swap(a, b)
  a, b = b, a
  [a, b]
end
p swap(1, 2)

# 段階38: 式展開を含む Symbol → "...".to_sym
k = 3
p "key#{k}".to_sym

# 段階38: 添字への多重代入 → 一時変数で1つずつ
ys = [1, 2]
t = ys[0]
ys[0] = ys[1]
ys[1] = t
p ys
