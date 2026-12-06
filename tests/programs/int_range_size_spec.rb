# 段階125: Integer の Range の size の仕様（docs/decisions/2026-12-07-int-range-size.md）。
# 端がどちらも Integer の Range の size は要素の数で、Range の Enumerator の size もそこから数える

# a から b までの Integer の数
def span(a, b)
  (a..b).size
end

# a から b の手前までの Integer の数
def gap(a, b)
  (a...b).size
end

# 1 から n までを k 個ずつに分けたときの組の数
def groups(n, k)
  (1..n).each_slice(k).size
end

p span(1, 10), span(5, 1), gap(2, 7), gap(7, 2)
p groups(10, 3), groups(0, 4), groups(-2, 2)
