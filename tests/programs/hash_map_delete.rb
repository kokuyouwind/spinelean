# 値を集める繰り返し（map・count・sum と Enumerable の本体）の途中の Hash#delete
# （docs/decisions/2026-12-17-hash-delete-during-map.md）。まだ渡していない組を消すと、その組は渡されず、集めた値にも入らない。
# Spinel は組を詰めるので、いまの組やもう渡した組を消すと次の組を飛ばす（spinel_bug_hash_delete_during_each.rb）。
# ここでは、まだ渡していない組だけを消す。Spinel と違う形は spinel_bug_hash_delete_during_map.rb。

# 互いを指す組（a => b と b => a）を1回ずつ並べる。組を渡すたびに相手の組を消す
def pairs(h)
  h.map { |k, v| h.delete(v); [k, v] }
end

# 組の配列を1つ受けるブロック（Enumerable の本体の each が組の新しい配列を渡す）で、pairs のキーだけを並べる
def pair_keys(h)
  h.map { |e| h.delete(e[1]); e[0] }
end

# 組を分解するブロック（|(k, v)|）で、pairs と同じ組を並べる
def pairs_m(h)
  h.map { |(k, v)| h.delete(v); [k, v] }
end

# pairs が出す組の数
def pair_count(h)
  h.count { |k, v| h.delete(v); true }
end

# pairs が出す組のキーの和
def pair_sum(h)
  h.sum { |k, v| h.delete(v); k }
end

# 組を分解するブロック（|(k, v)|）で、pair_count と同じ数
def pair_count_m(h)
  h.count { |(k, v)| h.delete(v); true }
end

# 組を分解するブロック（|(k, v)|）で、pair_sum と同じ和
def pair_sum_m(h)
  h.sum { |(k, v)| h.delete(v); k }
end

p pairs({1 => 2, 2 => 1, 3 => 4, 4 => 3})
p pairs({5 => 7, 6 => 8, 7 => 5, 8 => 6})
p pairs({})
p pair_keys({1 => 2, 2 => 1, 3 => 4, 4 => 3})
p pair_keys({5 => 7, 6 => 8, 7 => 5, 8 => 6, 9 => 9})
p pairs_m({1 => 2, 2 => 1, 3 => 4, 4 => 3})
p pair_count({1 => 2, 2 => 1, 3 => 4, 4 => 3})
p pair_count({5 => 7, 6 => 8, 7 => 5, 8 => 6, 9 => 10})
p pair_sum({1 => 2, 2 => 1, 3 => 4, 4 => 3})
p pair_sum({5 => 7, 6 => 8, 7 => 5, 8 => 6, 9 => 10})
p pair_count_m({1 => 2, 2 => 1, 3 => 4, 4 => 3})
p pair_sum_m({5 => 7, 6 => 8, 7 => 5, 8 => 6, 9 => 10})

h = {1 => 10, 2 => 20, 3 => 30, 4 => 40, 5 => 50}
p h.map { |k, v| h.delete(k + 1); k * 100 + v }, h
h = {1 => 10, 2 => 20, 3 => 30, 4 => 40}
p h.sum { |k, v| h.delete(3); v }, h
h = {1 => 10, 2 => 20, 3 => 30, 4 => 40}
p h.sum(5) { |k, v| h.delete(4); k }, h
h = {1 => 10, 2 => 20, 3 => 30, 4 => 40}
p h.count { |k, v| h.delete(k + 2); v > 15 }, h
h = {1 => 10, 2 => 20, 3 => 30}
p h.map { |(k, v)| h.delete(2); k }, h
h = {1 => 10, 2 => 20, 3 => 30}
p h.count { |(k, v)| h.delete(3); true }, h
h = {1 => 10, 2 => 20, 3 => 30, 4 => 40}
p h.find { |k, v| h.delete(2); k > 1 }, h
h = {1 => 10, 2 => 20, 3 => 30}
p h.any? { |k, v| h.delete(2); k == 2 }, h
h = {1 => 10, 2 => 20, 3 => 30, 4 => 40}
p h.each_with_object([]) { |(k, v), acc| h.delete(k + 1); acc << v }, h
h = {1 => 10, 2 => 20, 3 => 30}
p h.min_by { |k, v| h.delete(2); -v }, h
h = {1 => 10, 2 => 20, 3 => 30}
p h.sum { |(k, v)| h.delete(3); k }, h
h = {1 => 10, 2 => 20, 3 => 30}
p h.sum(5) { |e| h.delete(3); e[1] }, h
