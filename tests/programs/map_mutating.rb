# 段階107: 元の配列を書き換えるブロックを渡す map（docs/decisions/2026-12-06-map-mutating.md）
# map は毎回いまの長さを読み直す（CRuby の rb_ary_collect）ので、ブロックが受け手を縮めれば早く終わり、伸ばせば長く続く

# 読みながら末尾を取り除く: 前から半分（切り上げ）だけを 10 倍にして返す
def map_pop_half(xs)
  xs.map { |x| xs.pop; x * 10 }
end

# 読みながら末尾に足す: [k] から k, k - 1, ..., 0 を並べる
def countdown(k)
  xs = [k]
  xs.map do |x|
    xs << x - 1 if x > 0
    x
  end
end

# with_index でも同じ: 前から半分（切り上げ）の x * i
def scaled_pop_half(xs)
  xs.map.with_index { |x, i| xs.pop; x * i }
end

a = [1, 2, 3, 4, 5]
p map_pop_half(a)
p a
p map_pop_half([])
p countdown(3)
p countdown(0)
b = [4, 5, 6, 7]
p scaled_pop_half(b)
p b
