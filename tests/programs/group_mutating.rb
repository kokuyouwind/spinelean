# 段階96: 受け手を書き換えるブロックを渡す Array#group_by と、Hash#group_by
# Array#group_by は Enumerable の本体が each で要素を渡す。each は毎回いまの長さと i 番目を読み直すので、
# ブロックが元の配列を縮めると早く終わり、伸ばすと足した要素もブロックに渡る。
# Hash#group_by は組ごとに新しい配列 [k, v] を作ってブロックに渡し、値の配列にはその組の配列が入る。

# 毎回末尾を取り除く: 前から半分（切り上げ）だけを読み、元の配列には前から半分（切り捨て）が残る
def group_pop_half(xs)
  xs.group_by { |x| xs.pop; x }
end

# 10 より小さい要素を読んだら、その 10 倍を末尾に足す。キーは 2 で割った余り
def group_grow(xs)
  g = xs.group_by { |x| xs << x * 10 if x < 10; x % 2 }
  [g, xs]
end

# Hash の組をキーごとに順に集めながら、値で集める
def hash_group_seen(h)
  seen = []
  g = h.group_by { |k, v| seen << k; v }
  [g, seen]
end

# まだ読んでいない組の値を書き換える: 次のキーの値を 1 増やす
def hash_group_bump(h)
  g = h.group_by { |k, v| h[k + 1] = h[k + 1] + 1 if h.key?(k + 1); v % 2 }
  [g, h]
end

a = [1, 2, 3, 4, 5]
p group_pop_half(a)
p a
p group_pop_half([7])
p group_pop_half([])
p group_grow([1, 8, 3])
p group_grow([20, 31])
p hash_group_seen({ 1 => "a", 2 => "b", 3 => "a", 4 => "c" })
p hash_group_seen({ "x" => 1, "y" => 1 })
p hash_group_seen({})
p hash_group_bump({ 1 => 10, 2 => 20, 3 => 31 })
p hash_group_bump({ 5 => 0 })
