# spinel-bug: reports/2026-12-10-hash-slice-cons-stale-values.md
# Hash の each_cons(k)・each_slice(k)（ブロックなし）の Enumerator の count・all? のブロックが、回している最中の受け手の Hash h の
# 既にあるキーの値を Hash#[]= で書き換える。each は組をその都度読むので、まだ読んでいない組の書き換えた値が後の窓・区切りに入る
# （docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md）。Spinel は回す前の値のまま窓・区切りを作る。

# キーが 0, 1, …, L - 1 の Hash で、j 番目の窓が j + k 番目の組の値を窓の最初の組の値に書き換える（hash_cons_rewrite.rb の
# cycle_vals と同じ）。窓の最後の組はその書き換えのあとに読むので、値ははじめの k 個を繰り返したものになる。
# 最後の組の値が正の窓を数える
def cycle_count(h, k)
  h.each_cons(k).count { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > 0 }
end

# 同じ書き換えをしながら、どの窓も最後の組の値が t 以下か
def cycle_all(h, k, t)
  h.each_cons(k).all? { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] <= t }
end

# k 個ずつの区切りで、j 番目の区切りが次の区切りの最初の組の値を、自分の最初の組の値に書き換える。
# 最初の組の値が正の区切りを数える（どの区切りの最初の値も、はじめの組の値になる）
def carry_count(h, k)
  h.each_slice(k).count { |s| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] > 0 }
end

h = { 0 => 5, 1 => -7, 2 => 0, 3 => 0, 4 => 0 }
p cycle_count(h, 2)
p h
p cycle_count({ 0 => 1, 1 => 2, 2 => -3, 3 => -4, 4 => 5, 5 => -6 }, 3)
p cycle_count({ 0 => 1 }, 2)
p cycle_all({ 0 => 1, 1 => 2, 2 => 9, 3 => 9 }, 2, 2)
p cycle_all({ 0 => 1, 1 => 3, 2 => 0, 3 => 0 }, 2, 2)
h = { 0 => 4, 1 => 3, 2 => 0, 3 => 9, 4 => 0 }
p carry_count(h, 2)
p h
p carry_count({ 0 => -1, 1 => 3, 2 => 5, 3 => 7, 4 => 2 }, 2)
p carry_count({ 0 => 1, 1 => 3, 2 => -5, 3 => 7, 4 => -2, 5 => 1, 6 => -1 }, 3)
