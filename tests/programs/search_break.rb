# 段階7（block_given?・next・break・トップレベルのメソッドへのブロック）の目標プログラム。
# 定理は lean/SpinelSem/Specs/SearchBreak.lean。docs/decisions/2026-11-30-block-control.md

# 0 から n - 1 までを順にブロックに渡し、n を返す（ブロックから break で途中で抜けられる）
def each_below(n)
  i = 0
  while i < n
    yield i
    i = i + 1
  end
  n
end

# 配列 xs で t が最初に現れる位置。なければ nil（見つけたら break で探索をやめる）
def index_of(xs, t)
  found = nil
  each_below(xs.size) do |i|
    if xs[i] == t
      found = i
      break
    end
  end
  found
end

# ブロックがあれば 0 から n - 1 までをブロックで変換した値の和、なければ 0 + 1 + ... + (n - 1)
def sum_below(n)
  s = 0
  each_below(n) do |i|
    if block_given?
      s = s + yield(i)
    else
      s = s + i
    end
  end
  s
end

# 0 から n - 1 までの奇数の和（next で偶数を飛ばす）
def odd_sum(n)
  s = 0
  each_below(n) do |i|
    next if i % 2 == 0
    s = s + i
  end
  s
end

xs = [4, 8, 15, 16, 23, 42]
puts index_of(xs, 16)
puts index_of(xs, 5)
puts sum_below(5)
puts sum_below(5) { |i| i * i }
puts odd_sum(10)
puts each_below(3) { |i| break i * 100 if i == 2 }
