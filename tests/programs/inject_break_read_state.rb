# inject・reduce のブロックの値が、ブロックが書き換える外の変数を読む形（break で抜けてよい）

# 位置で重みをつけた和: 1 番目は 1 倍、2 番目は 2 倍、…。u より大きい要素の手前で止める
def weighted_until(xs, u)
  n = 0
  xs.inject(0) { |a, x| n += 1; break a if x > u; a + n * x }
end

# 先頭からの和（外の変数 s）を足し合わせる。先頭からの和が u を超えたら、その手前で止める
def prefix_total(xs, u)
  s = 0
  xs.inject(0) { |a, x| s += x; break a if s > u; a + s }
end

# 初期値なしの reduce で位置の重みをつけた和（先頭は 1 倍のまま）。負の要素の手前で止める
def weighted_until_neg(xs)
  n = 1
  xs.reduce { |a, x| n += 1; break a if x < 0; a + n * x }
end

puts weighted_until([3, 1, 4, 10, 5], 5)
puts weighted_until([1, 2, 3], 5)
puts weighted_until([], 5)
puts prefix_total([1, 2, 3, 4], 6)
puts prefix_total([2, -1, 5], 100)
puts prefix_total([], 0)
puts weighted_until_neg([3, 1, 4, -1, 5])
puts weighted_until_neg([2, 5])
p weighted_until_neg([])
puts weighted_until_neg([-4, 2, -1])
