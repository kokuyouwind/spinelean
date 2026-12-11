# spinel-bug: reports/2026-12-10-hash-slice-cons-stale-values.md
# Hash の each_cons(k)・each_slice(k)（ブロックなし）の Enumerator の find・find_index のブロックが、回している最中の受け手の Hash h の
# 既にあるキーの値を Hash#[]= で書き換える。each は組をその都度読むので、まだ読んでいない組の書き換えた値が後の窓・区切りに入る
# （docs/decisions/2026-12-11-hash-slice-cons-find-rewrite.md）。Spinel は回す前の値のまま窓・区切りを作る。

# キーが 0, 1, …, L - 1 の Hash で、j 番目の窓が j + k 番目の組の値を窓の最初の組の値に書き換える
# （hash_slice_cons_pred_rewrite.rb の cycle_count と同じ）。最後の組の値が t より大きい最初の窓を返す
def cycle_find(h, k, t)
  h.each_cons(k).find { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > t }
end

# 同じ書き換えで、最後の組の値が t より大きい最初の窓の位置を返す
def cycle_find_index(h, k, t)
  h.each_cons(k).find_index { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > t }
end

# k 個ずつの区切りで、j 番目の区切りが次の区切りの最初の組の値を自分の最初の組の値に書き換える
# （carry_count と同じ）。最初の組の値が t より大きい最初の区切りを返す（どの区切りの最初の値も、はじめの組の値になる）
def carry_find(h, k, t)
  h.each_slice(k).find { |s| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] > t }
end

h = { 0 => 5, 1 => -7, 2 => 0, 3 => 0, 4 => 0 }
p cycle_find(h, 2, 0)
p h
p cycle_find({ 0 => 1, 1 => 2, 2 => -3, 3 => -4, 4 => 5, 5 => -6 }, 3, 1)
p cycle_find({ 0 => 1, 1 => 2, 2 => 9, 3 => 9 }, 2, 5)
p cycle_find({ 0 => 1 }, 2, 0)
h = { 0 => -2, 1 => 3, 2 => 0, 3 => 0, 4 => 0, 5 => 0 }
p cycle_find_index(h, 3, 2)
p h
p cycle_find_index({ 0 => 4, 1 => 3, 2 => 9, 3 => 9 }, 2, 5)
p cycle_find_index({ 0 => 1, 1 => 1, 2 => 8 }, 2, 0)
h = { 0 => 4, 1 => 3, 2 => 0, 3 => 9, 4 => 0 }
p carry_find(h, 2, 3)
p h
p carry_find({ 0 => -1, 1 => 3, 2 => 5, 3 => 7, 4 => 2 }, 2, 0)
