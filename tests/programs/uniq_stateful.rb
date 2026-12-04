# 段階88: 状態を変えるブロックを渡す Array#uniq
# ブロックは呼び出し元の変数を書き換え、出力し、配列に足す。要素が2つ以上の配列だけを使う
# （要素が1つ以下だと CRuby はブロックを呼ばず、Spinel は呼ぶ。reports/2026-12-03-uniq-block-single.md）。

# 3 で割った余りではじめて出た要素を残し、ブロックを呼んだ回数も返す
def uniq_mod_count(xs)
  calls = 0
  r = xs.uniq { |x| calls += 1; x % 3 }
  [r, calls]
end

# キーが呼んだ回数で決まる: k 個ずつの組の先頭だけが残る
def batch_heads(xs, k)
  i = 0
  xs.uniq { |x| i += 1; (i - 1) / k }
end

# ブロックの中で出力しながら、絶対値ではじめて出た要素を残す
def uniq_abs_logged(xs)
  xs.uniq do |x|
    puts "key #{x.abs}"
    x.abs
  end
end

# ブロックの中で別の配列に足していく
def uniq_seen(xs)
  seen = []
  r = xs.uniq { |s| seen << s.length; s.length }
  [r, seen]
end

p uniq_mod_count([4, 7, 2, 9, 5, 3])
p uniq_mod_count([1, 1])
p uniq_mod_count([])
p batch_heads([10, 20, 30, 40, 50, 60, 70], 3)
p batch_heads([1, 2], 1)
p uniq_abs_logged([3, -3, 2, -2, 3])
p uniq_seen(["a", "bb", "c", "dd", "eee"])
