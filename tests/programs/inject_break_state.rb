# inject・reduce のブロックが状態を変えてから break で抜ける形（外の変数を数える・外の配列に積む）

# 調べた要素の数（u より大きい要素で止めたときはその要素まで数える）
def seen_until(xs, u)
  n = 0
  xs.inject(0) { |a, x| n += 1; break a if x > u; a + x }
  n
end

# 1..k を足していき、u を超える要素の手前で止める。調べた要素を順に積んで返す（超えた要素も積む）
def push_until(k, u)
  out = []
  (1..k).inject(0) { |a, x| out << x; break a if a + x > u; a + x }
  out
end

# 初期値なしの reduce: ブロックに渡した要素の数（負の要素で止めたときはその要素まで数える）
def compared_until_neg(xs)
  n = 0
  xs.reduce { |a, x| n += 1; break a if x < 0; a > x ? a : x }
  n
end

puts seen_until([1, 2, 3, 10, 4], 5)
puts seen_until([1, 2, 3], 5)
puts seen_until([], 5)
p push_until(10, 12)
p push_until(3, 100)
p push_until(0, 5)
puts compared_until_neg([3, 7, 2, -1, 9])
puts compared_until_neg([4])
puts compared_until_neg([])
puts compared_until_neg([-5, -6, 1])
