# spinel-bug: reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md
# Hash の each_with_object(memo)（ブロックなし）の Enumerator の all?・none? のブロックが、回している最中の受け手の Hash h の
# 既にあるキー memo の値を Hash#[]= で書き換える。既にあるキーへの代入は回している最中でもよく、each は組をその都度読むので、
# まだ読んでいない組の書き換えた値が後でブロックに渡る（docs/decisions/2026-12-11-hash-ewo-pred-rewrite.md）。
# Spinel は回す前の値のまま判定する。

# 組の値がどれも memo 以下か。負の値の組に出会ったら memo のキーの値を 0 に書き換える
def all_rewrite(h, k)
  h.each_with_object(k).all? { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] <= m }
end

# memo より大きい値の組がないか。負の値の組に出会ったら memo のキーの値を 0 に書き換える
def none_rewrite(h, k)
  h.each_with_object(k).none? { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] > m }
end

h = { 1 => -1, 2 => 9 }
p all_rewrite(h, 2)
p h
h = { 2 => 9, 1 => -1 }
p all_rewrite(h, 2)
p h
h = { 1 => -1, 2 => 9, 3 => 5 }
p all_rewrite(h, 2)
p h
p all_rewrite({ 1 => 3, 2 => 1 }, 2)
g = { 1 => -1, 2 => 9 }
p none_rewrite(g, 2)
p g
g = { 3 => -4, 1 => 7, 2 => 9 }
p none_rewrite(g, 2)
p g
p none_rewrite({ 2 => -3, 1 => 1 }, 2)
