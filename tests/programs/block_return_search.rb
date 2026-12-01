# 段階14（ブロックの中の return・&blk に渡すブロックの break・Integer の桁数つきの丸め）の目標プログラム。
# 定理は lean/SpinelSem/Specs/BlockReturnSearch.lean。docs/decisions/2026-12-01-block-return.md

# 0 から n - 1 までを順にブロックに渡し、n を返す
def each_below(n)
  i = 0
  while i < n
    yield i
    i = i + 1
  end
  n
end

# 配列 xs で t が最初に現れる位置。なければ nil（見つけたら、ブロックの中の return で index_of から戻る）
def index_of(xs, t)
  each_below(xs.size) { |i| return i if xs[i] == t }
  nil
end

# n をブロックに渡し、その値に 1 を足す
def apply_plus1(n, &b)
  b.call(n) + 1
end

# x が cap を超えたら、ブロックの break で apply_plus1 の呼び出しを cap で終える。そうでなければ 2x + 1
def bounded(x, cap)
  apply_plus1(x) { |y| break cap if y > cap; y * 2 }
end

# 金額を 100 円単位に切り捨てた値と切り上げた値の差（100 の倍数なら 0、そうでなければ 100）
def round_gap(n)
  n.ceil(-2) - n.floor(-2)
end

xs = [4, 8, 15, 16, 23, 42]
puts index_of(xs, 16)
puts index_of(xs, 5)
puts bounded(10, 50)
puts bounded(70, 50)
puts round_gap(1234)
puts round_gap(-1200)
puts 1234.floor(-2)
puts -1234.truncate(-2)
