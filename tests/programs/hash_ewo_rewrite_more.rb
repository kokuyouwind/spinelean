# spinel-bug: reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md
# Hash の each_with_object(memo)（ブロックなし）の Enumerator の any?・find_index・count のブロックが、回している最中の受け手の
# Hash h の既にあるキー memo の値を Hash#[]= で書き換える。each は組をその都度読むので、まだ読んでいない組の書き換えた値が
# 後でブロックに渡る（docs/decisions/2026-12-11-hash-ewo-rewrite-more.md）。
# Spinel は回す前の値のまま判定する。

# memo より大きい値の組があるか。負の値の組に出会ったら memo のキーの値を 0 に書き換える
def any_rewrite(h, k)
  h.each_with_object(k).any? { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] > m }
end

# memo より大きい値の最初の組の位置。負の値の組に出会ったら memo のキーの値を 0 に書き換える
def find_index_rewrite(h, k)
  h.each_with_object(k).find_index { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] > m }
end

# memo より大きい値の組の数。負の値の組に出会ったら memo のキーの値を 0 に書き換える
def count_rewrite(h, k)
  h.each_with_object(k).count { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] > m }
end

h = { 1 => -1, 2 => 9 }
p any_rewrite(h, 2)
p h
h = { 2 => 9, 1 => -1 }
p any_rewrite(h, 2)
p h
p any_rewrite({ 1 => 1, 2 => 2 }, 2)
h = { 1 => -1, 3 => 1, 2 => 9 }
p find_index_rewrite(h, 2)
p h
h = { 3 => 1, 2 => 9, 1 => -1 }
p find_index_rewrite(h, 2)
p h
p find_index_rewrite({ 2 => -5, 1 => 1 }, 2)
h = { 1 => -1, 2 => 9, 3 => 5, 4 => 1 }
p count_rewrite(h, 2)
p h
h = { 2 => 9, 3 => 5, 1 => -1 }
p count_rewrite(h, 2)
p h
