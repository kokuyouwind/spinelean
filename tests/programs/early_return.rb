# 段階12の目標プログラム（docs/decisions/2026-12-01-return.md）: メソッドからの早期 return
# 仕様の証明は lean/SpinelSem/Specs/EarlyReturn.lean

# 符号（ガード節の return）
def sign(x)
  return -1 if x < 0
  return 0 if x == 0
  1
end

# 正の数なら 2 倍、そうでなければ nil（値なしの return）
def double_positive(x)
  return unless x > 0
  x * 2
end

# 整数の平方根（while の中の return）。負の数は 0
def isqrt(n)
  i = 0
  while true
    return i if (i + 1) * (i + 1) > n
    i += 1
  end
end

# a 以上 b 以下で最初の k の倍数（Range#each のブロックの中の return）。なければ nil
def first_multiple(a, b, k)
  (a..b).each { |i| return i if i % k == 0 }
  nil
end

puts sign(-5)
puts sign(0)
puts sign(42)
puts double_positive(7)
puts double_positive(-7)
puts isqrt(0)
puts isqrt(15)
puts isqrt(16)
puts isqrt(1000000)
puts first_multiple(10, 20, 7)
puts first_multiple(1, 5, 6)
puts first_multiple(-10, -1, 4)
