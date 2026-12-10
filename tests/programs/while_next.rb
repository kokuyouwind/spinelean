# while の中で next を使う。1 から n までのうち偶数を next で飛ばす
# （docs/decisions/2026-12-11-while-next.md）。

# 奇数の和: 条件が偽になって抜ける。1 + 3 + ... は ((n + 1) / 2) の2乗
def odd_sum(n)
  i = 0
  s = 0
  while i < n
    i += 1
    next if i % 2 == 0
    s += i
  end
  s
end

# d の倍数でない数を next で飛ばし、最初の倍数を覚えて break する。d <= n なら d、ほかは nil
def first_multiple(n, d)
  i = 0
  r = nil
  while i < n
    i += 1
    next if i % d != 0
    r = i
    break
  end
  r
end

p odd_sum(0), odd_sum(1), odd_sum(6), odd_sum(7)
p first_multiple(10, 3), first_multiple(2, 3), first_multiple(5, 5)
