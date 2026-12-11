# spinel-bug: reports/2026-12-10-hash-slice-cons-stale-values.md
# Hash の each_cons(k)・each_slice(k)（ブロックなし）の Enumerator に、引数を省いた with_index か each_with_index を重ねた
# Enumerator の count・find_index・any? のブロックが、回している最中の受け手の Hash h の既にあるキーの値を Hash#[]= で書き換える。
# hash_wi_rewrite.rb の番号を 0 から数える形（docs/decisions/2026-12-11-hash-ewi-rewrite.md）。Spinel は回す前の値のまま窓・区切りを作る。

# キーが 0, 1, …, L - 1 の Hash で、j 番目の窓が j + k 番目の組の値を窓の最初の組の値に書き換える。最後の組の値が窓の番号より
# 大きい窓を数える
def cycle_ewi_count(h, k)
  h.each_cons(k).each_with_index.count { |w, i| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > i }
end

# 同じ書き換えで、最後の組の値が窓の番号より大きい最初の窓の位置を返す
def cycle_wi0_find_index(h, k)
  h.each_cons(k).with_index.find_index { |w, i| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > i }
end

# 同じ書き換えで、最後の組の値が窓の番号より大きい最初の窓と番号の組を返す（値を2つ渡す Enumerator の find）
def cycle_wi0_find(h, k)
  h.each_cons(k).with_index.find { |w, i| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > i }
end

# k 個ずつの区切りで、j 番目の区切りが次の区切りの最初の組の値を自分の最初の組の値に書き換える。最初の組の値が区切りの番号
# より小さい区切りがあるか（どの区切りの最初の値も、はじめの組の値になる）
def carry_ewi_any(h, k)
  h.each_slice(k).each_with_index.any? { |s, i| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] < i }
end

h = { 0 => 5, 1 => -7, 2 => 0, 3 => 0, 4 => 0 }
p cycle_ewi_count(h, 2)
p h
p cycle_ewi_count({ 0 => 1, 1 => 2, 2 => -3, 3 => -4, 4 => 5, 5 => -6 }, 3)
p cycle_ewi_count({ 0 => 1 }, 2)
h = { 0 => -5, 1 => -9, 2 => 9, 3 => 9, 4 => 9 }
p cycle_wi0_find_index(h, 2)
p h
p cycle_wi0_find_index({ 0 => 4, 1 => 1, 2 => 9, 3 => 9 }, 2)
p cycle_wi0_find_index({ 0 => 5, 1 => -2, 2 => -3, 3 => 0, 4 => 0, 5 => 0 }, 3)
h = { 0 => -5, 1 => -9, 2 => 9, 3 => 9, 4 => 9 }
p cycle_wi0_find(h, 2)
p h
p cycle_wi0_find({ 0 => 4, 1 => 1, 2 => 9, 3 => 9 }, 2)
p cycle_wi0_find({ 0 => 1, 1 => 0, 2 => 0 }, 2)
h = { 0 => 1, 1 => 3, 2 => 0, 3 => 9, 4 => 0, 5 => 7 }
p carry_ewi_any(h, 2)
p h
p carry_ewi_any({ 0 => 5, 1 => 0, 2 => -5, 3 => 0, 4 => -2, 5 => 0 }, 2)
p carry_ewi_any({ 0 => -1 }, 3)
