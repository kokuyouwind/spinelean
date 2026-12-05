# spinel-bug: reports/2026-12-04-arith-seq-array.md
# spinel-bug: reports/2026-12-04-float-step-endless-block.md
# 段階103: 終わりのない列の with_index(offset)・ブロックなしの each_with_index と、Float の終わりのない step
# （docs/decisions/2026-12-05-endless-with-index.md）
# 段階104: Integer の受け手で幅が Float の終わりのない step（docs/decisions/2026-12-06-float-finite.md）

# a, a + s, a + 2s, ... のうち、はじめて lim を越える値の添字を off から数えたもの
def index_over_from(a, s, lim, off)
  a.step(nil, s).with_index(off) { |v, i| if v > lim then break i end }
end

# 同じことを、ブロックなしの with_index(off) が返す Enumerator の each でする
def index_over_each(a, s, lim, off)
  e = a.step(nil, s).with_index(off)
  e.each { |v, i| if v > lim then break i end }
end

# ブロックなしの each_with_index が返す Enumerator の each で、k 番目の値を返す
def kth_value(a, s, k)
  a.step(nil, s).each_with_index.each { |v, i| if i == k then break v end }
end

# 終わりのない列のはじめの 0 個
def first_none(a, s)
  a.step(nil, s).first(0)
end

# ブロックなしの each_with_index が返す Enumerator の next と peek
def first_pairs(a, s)
  e = a.step(nil, s).each_with_index
  [e.next, e.next, e.peek, e.first(2)]
end

# Float の終わりのない step: 1.0, 1.5, 2.0, ... のうち、はじめて lim を越える値
def float_over(lim)
  1.0.step(nil, 0.5) { |x| if x > lim then break x end }
end

# 幅が負の Float の終わりのない step: 2.0, 1.75, 1.5, ... のうち、はじめて lim を下回る値
def float_under(lim)
  2.0.step(nil, -0.25) { |x| if x < lim then break x end }
end

# Integer の受け手で幅が Float の終わりのない step: a, a + 0.5, a + 1.0, ... のうち、はじめて lim を越える値（Float）
def int_float_over(a, lim)
  a.step(nil, 0.5) { |x| if x > lim then break x end }
end

p index_over_from(1, 3, 10, 1)
p index_over_from(10, -2, -1, 100)
p index_over_from(0, 1, 0, -5)
p index_over_each(1, 3, 10, 1)
p index_over_each(-5, 2, 0, 0)
p kth_value(1, 3, 0)
p kth_value(7, -4, 3)
p first_none(1, 2)
p first_pairs(5, 5)
p float_over(3.2)
p float_over(0.0)
p float_under(1.0)
p float_under(-0.1)
p int_float_over(1, 3.2)
p int_float_over(-3, -3.0)
