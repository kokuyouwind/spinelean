# `to_enum(:gen)` の Enumerator は、yield が渡した値の数を見る
def gen
  return to_enum(:gen) unless block_given?

  yield 1, 0
  yield 2, 3
end
p gen.to_a
gen { |a, b| p [a, b] }
