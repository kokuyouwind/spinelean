# 配列の each のブロックが受け手の配列を伸ばす。each は毎回いまの長さを読み直すので、ブロックが足した要素も回る
# （docs/decisions/2026-12-10-array-each-grow.md）。

# 配列が m 個より短ければ、いま渡った要素を足す。i 回目が足すのは i 番目の要素なので、配列ははじめの要素を繰り返して
# m 個まで伸び、ブロックは m 回呼ばれる
def echo_upto(xs, m)
  c = 0
  xs.each { |x| c += 1; xs << x if xs.size < m }
  c
end

# いつも足すと、足した要素がまた渡るので終わらない（要素が1つ以上なら。ここでは空の配列でだけ呼ぶ）
def echo_forever(xs)
  c = 0
  xs.each { |x| c += 1; xs << x }
  c
end

# each_cons(k) も配列の each で要素を集めるので、窓の最初の要素をいつも足すと終わらない（要素が k 個以上なら。ここでは
# 窓が1つもできない配列でだけ呼ぶ）
def cons_forever(xs, k)
  xs.each_cons(k) { |w| xs << w[0] }
  xs
end

a = [1, 2, 3]
p echo_upto(a, 7), a
b = [:x]
p echo_upto(b, 4), b
d = [1, 2, 3, 4, 5]
p echo_upto(d, 3), d
e = []
p echo_upto(e, 3), e
f = []
p echo_forever(f), f
p cons_forever([1], 2), cons_forever([], 1)
