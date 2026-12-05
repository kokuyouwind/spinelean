# 段階100: Range#first(n)・last(n) の仕様の例（lean/SpinelSem/Specs/RangeLastSpec.lean）

# 1 から n までのうち最後の k 個
def tail(n, k)
  (1..n).last(k)
end

# a から b の手前までのうち最初の k 個
def head(a, b, k)
  (a...b).first(k)
end

# b までの最後の k 個（始まりのない Range）
def upto_last(b, k)
  (..b).last(k)
end

p tail(10, 3)
p tail(2, 5)
p tail(0, 2)
p tail(5, 0)
p head(3, 7, 2)
p head(3, 7, 9)
p head(7, 3, 1)
p upto_last(5, 3)
p upto_last(-1, 2)
p upto_last(5, 0)
