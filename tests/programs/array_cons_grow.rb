# 配列の each_cons(k) のブロックが受け手の配列を伸ばす。each_cons は Enumerable のもので、窓を組み立てるブロックを配列の each に
# 渡す。each は毎回いまの長さを読み直すので、ブロックが足した要素も窓に入って回る（docs/decisions/2026-12-10-array-cons-grow.md）。

# 窓ごとに、配列が m 個より短ければ窓の最初の要素を足す。j 番目の窓が足すのは j 番目の要素なので、
# 配列ははじめの要素を繰り返して m 個まで伸びる
def repeat_cons(xs, k, m)
  xs.each_cons(k) { |w| xs << w[0] if xs.size < m }
  xs
end

p repeat_cons([1, 2, 3], 2, 7), repeat_cons([1, 2, 3], 3, 8), repeat_cons([5], 1, 4)
# 窓が1つもなければ伸びない。はじめから m 個以上なら足さない
p repeat_cons([1, 2], 3, 5), repeat_cons([1, 2, 3, 4], 2, 3), repeat_cons([], 1, 2)
p repeat_cons([:a, :b], 2, 5)

# 足した要素も窓に入る: 窓の和を足すと、足した和がまた次の窓に入る
c = []
d = [1, 2]
d.each_cons(2) { |w| c << w; d << w.sum if d.size < 5 }
p c, d
