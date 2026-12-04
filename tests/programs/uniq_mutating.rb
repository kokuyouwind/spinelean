# 段階90: 元の配列を書き換えるブロックを渡す Array#uniq
# CRuby の rb_ary_uniq は毎回いまの長さと i 番目を読み直すので、ブロックが元の配列を縮めると早く終わり、
# 伸ばすと足した要素もブロックに渡る。要素が2つ以上の配列だけを使う
# （要素が1つ以下だと CRuby はブロックを呼ばず、Spinel は呼ぶ。reports/2026-12-03-uniq-block-single.md）。

# 毎回末尾を取り除く: 前から半分（切り上げ）だけを読み、元の配列には前から半分（切り捨て）が残る
def uniq_pop_half(xs)
  xs.uniq { |x| xs.pop; x }
end

# 10 より小さい要素を読んだら、その 10 倍を末尾に足す。キーは 7 で割った余り
def uniq_grow(xs)
  r = xs.uniq { |x| xs << x * 10 if x < 10; x % 7 }
  [r, xs]
end

# 毎回先頭を取り除く: 読む位置は進み、配列は前から縮む
def uniq_shift(xs)
  r = xs.uniq { |x| xs.shift; x }
  [r, xs]
end

# 1 番目をいま読んだ要素で上書きする
def uniq_overwrite(xs)
  r = xs.uniq { |x| xs[1] = x; x }
  [r, xs]
end

a = [1, 2, 3, 4, 5]
p uniq_pop_half(a)
p a
b = [4, 4, 1, 2]
p uniq_pop_half(b)
p b
p uniq_pop_half([7, 7])
p uniq_grow([1, 8, 3])
p uniq_grow([20, 30])
p uniq_shift([3, 1, 2, 5, 3])
p uniq_overwrite([1, 2, 3])
p uniq_overwrite([5, 6, 5, 7])
