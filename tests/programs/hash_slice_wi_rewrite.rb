# spinel-bug: reports/2026-12-10-hash-slice-cons-stale-values.md
# Hash の each_slice(k)（ブロックなし）の Enumerator に with_index(1) を重ねた Enumerator の all?・none?・find_index・find の
# ブロックが、回している最中の受け手の Hash h の既にあるキーの値を Hash#[]= で書き換える。each は組をその都度読むので、まだ読んでいない
# 区切りの最初の組の書き換えた値がその区切りに入る（hash_wi_rewrite.rb の carry_wi_any と同じ書き換え。
# docs/decisions/2026-12-11-hash-slice-wi-rewrite.md）。Spinel は回す前の値のまま区切りを作る。

# k 個ずつの区切りで、j 番目の区切りが次の区切りの最初の組の値を自分の最初の組の値に書き換える。どの区切りでも最初の組の値が
# 区切りの番号（1 から数える）より小さいか（どの区切りの最初の値も、はじめの組の値になる）
def carry_wi_all(h, k)
  h.each_slice(k).with_index(1).all? { |s, i| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] < i }
end

# 同じ書き換えで、最初の組の値が番号より小さい区切りがないか
def carry_wi_none(h, k)
  h.each_slice(k).with_index(1).none? { |s, i| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] < i }
end

# 同じ書き換えで、最初の組の値が番号より小さい最初の区切りの位置を返す
def carry_wi_find_index(h, k)
  h.each_slice(k).with_index(1).find_index { |s, i| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] < i }
end

# 同じ書き換えで、最初の組の値が番号より小さい最初の区切りと番号の組を返す（値を2つ渡す Enumerator の find）
def carry_wi_find(h, k)
  h.each_slice(k).with_index(1).find { |s, i| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] < i }
end

h = { 0 => 0, 1 => 3, 2 => 9, 3 => 9, 4 => 9 }
p carry_wi_all(h, 2)
p h
p carry_wi_all({ 0 => 2, 1 => 0, 2 => -5, 3 => 0, 4 => -2, 5 => 0 }, 2)
p carry_wi_all({ 0 => 7 }, 3)
h = { 0 => 3, 1 => 0, 2 => -9, 3 => 0, 4 => -9, 5 => 0 }
p carry_wi_none(h, 2)
p h
p carry_wi_none({ 0 => 2, 1 => 0, 2 => 9, 3 => 0, 4 => 9, 5 => 0 }, 2)
p carry_wi_none({ 0 => 1, 1 => 2 }, 3)
h = { 0 => 2, 1 => 0, 2 => -9, 3 => 0, 4 => -9, 5 => 0, 6 => -9 }
p carry_wi_find_index(h, 2)
p h
p carry_wi_find_index({ 0 => 5, 1 => 0, 2 => -9, 3 => 0 }, 2)
p carry_wi_find_index({ 0 => -3, 1 => 1 }, 1)
h = { 0 => 1, 1 => 4, 2 => -9, 3 => 6, 4 => 9 }
p carry_wi_find(h, 2)
p h
p carry_wi_find({ 0 => 3, 1 => 0, 2 => -9 }, 2)
p carry_wi_find({ 0 => 0, 1 => 8, 2 => 1 }, 3)
