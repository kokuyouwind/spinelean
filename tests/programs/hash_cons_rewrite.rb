# spinel-bug: reports/2026-12-10-hash-slice-cons-stale-values.md
# Hash の each_cons(k) のブロックが、受け手の Hash の既にあるキーの値を書き換える。each_cons は Enumerable のもので、
# 窓を組み立てるブロックを Hash の each に渡す。each は組をその都度読むので、まだ読んでいない組の書き換えは後の窓に入る
# （docs/decisions/2026-12-10-hash-cons-rewrite.md）。Spinel は回す前の値のまま窓を作る。

# キーが 0, 1, …, L - 1 の Hash で、j 番目の窓が j + k 番目の組の値を窓の最初の組の値に書き換える。
# j + k 番目の組を読むのはその後なので、値ははじめの k 個を繰り返したものになる
def cycle_vals(h, k)
  h.each_cons(k) { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x) }
  h
end

p cycle_vals({ 0 => 5, 1 => 7, 2 => 0, 3 => 0, 4 => 0 }, 2)
p cycle_vals({ 0 => 5, 1 => 7, 2 => 9, 3 => 0, 4 => 0, 5 => 1, 6 => 2 }, 3)
p cycle_vals({ 0 => :a, 1 => :b }, 2), cycle_vals({ 0 => 1 }, 2), cycle_vals({ 0 => 3, 1 => 4, 2 => 5 }, 1)

# 書き換えた値が窓に入る: 窓の2つの値の和を、2つ先の組の値に書く（フィボナッチ数）
f = { 0 => 1, 1 => 1, 2 => 0, 3 => 0, 4 => 0, 5 => 0 }
ws = []
f.each_cons(2) { |w| ws << w; x = w[1][0] + 1; f[x] = w[0][1] + w[1][1] if f.key?(x) }
p ws, f
