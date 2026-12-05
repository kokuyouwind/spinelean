# 段階102: 終わりのない ArithmeticSequence の each_with_index（docs/decisions/2026-12-05-frange-last-endless-index.md）
# 終わりのない列は自分では終わらないので、ブロックの break で止める

# a, a + s, a + 2s, ... のうち、はじめて lim を越える値の添字
def first_index_over(a, s, lim)
  a.step(nil, s).each_with_index { |v, i| if v > lim then break i end }
end

# 同じことを、外のローカル変数に入れてから break で抜けて返す
def first_index_over_var(a, s, lim)
  r = -1
  a.step(nil, s).each_with_index do |v, i|
    if v > lim
      r = i
      break
    end
  end
  r
end

# 2乗が lim を越える最初の値とその添字の組
def pair_over(a, s, lim)
  a.step(nil, s).each_with_index { |v, i| if v * v > lim then break [i, v] end }
end

# はじめの k 個の和
def sum_until(a, s, k)
  t = 0
  a.step(nil, s).each_with_index do |v, i|
    break if i == k
    t += v
  end
  t
end

p first_index_over(1, 3, 10)
p first_index_over(10, -2, -1)
p first_index_over(0, 1, 0)
p first_index_over_var(1, 3, 10)
p first_index_over_var(-5, 2, 0)
p pair_over(0, 3, 50)
p pair_over(-4, 1, 3)
p sum_until(1, 2, 4)
p sum_until(5, 1, 0)
