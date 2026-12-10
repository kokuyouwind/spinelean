# 配列の map・each_with_index・each_with_object・inject も、each と同じく毎回いまの長さを読み直す。ブロックが受け手の配列を
# 伸ばし続けると終わらない（docs/decisions/2026-12-11-array-iter-grow.md）。終わらない形は空の配列でだけ呼ぶ。

# 配列が m 個より短ければ、いま渡った要素を足す。map は足した要素も回るので、結果は元の要素を繰り返した m 個の配列
def map_upto(xs, m)
  xs.map { |x| xs << x if xs.size < m; x }
end

# いつも足すと、足した要素がまた渡るので終わらない
def map_forever(xs)
  xs.map { |x| xs << x; x }
end

# each_with_index は添字を足し続ける
def ewi_forever(xs)
  xs.each_with_index { |x, i| xs << i }
end

# each_with_object に受け手の配列そのものを渡し、memo に要素を足し続ける
def ewo_forever(xs)
  xs.each_with_object(xs) { |x, ys| ys << x }
end

# inject は回数を数えながら要素を足し続ける
def inject_forever(xs)
  xs.inject(0) { |n, x| xs << x; n + 1 }
end

a = [1, 2]
p map_upto(a, 5), a
b = [:p, :q, :r]
p map_upto(b, 2), b
p map_forever([]), ewi_forever([]), ewo_forever([]), inject_forever([])
c = [7]
p c.select { |x| c << x if c.size < 3; true }, c
d = [1, 2]
p d.each_with_index.to_a, d.each_with_index { |x, i| d << x * 10 if i < 2 }, d
e = [5]
p e.inject(0) { |n, x| e << x if e.size < 4; n + x }, e.reject { |x| e << x if e.size < 6; false }.size, e
f = [3]
p f.count { |x| f << x if f.size < 3; true }, f
