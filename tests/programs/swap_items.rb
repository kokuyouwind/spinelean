# 添字への多重代入で、配列の2つの要素を入れ替える（Specs/SwapItems.lean で仕様を証明する）
def swap(xs, i, j)
  xs[i], xs[j] = xs[j], xs[i]
  xs
end

a = [1, 2, 3, 4]
p swap(a, 0, 3)
p swap(a, 1, 1)
p a
