# 段階63: ブロックを覚える chunk の Enumerator の map（.to_a をすぐにつけない形）
# 偶奇が同じものが続く区切りの長さ
def run_sizes(xs)
  xs.chunk { |x| x.even? }.map { |_k, v| v.size }
end

# 区切りごとのキー（偶数の区切りなら true）
def run_keys(xs)
  xs.chunk { |x| x.even? }.map { |k, _v| k }
end

# 区切りごとのキーと長さの組
def run_pairs(xs)
  xs.chunk { |x| x.even? }.map { |k, v| [k, v.size] }
end

p run_sizes([2, 4, 1, 3, 5, 6])
p run_sizes([])
p run_keys([2, 4, 1, 3, 5, 6])
p run_pairs([1, 1, 2, 3])
p run_sizes([7, 9, 8]).sum
