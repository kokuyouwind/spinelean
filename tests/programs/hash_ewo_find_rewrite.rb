# spinel-bug: reports/2026-12-11-hash-ewo-enumr-pred-stale-values.md
# Hash の each_with_object(memo)（ブロックなし）の Enumerator の find のブロックが、回している最中の受け手の Hash h の
# 既にあるキー memo の値を Hash#[]= で書き換える。each は組をその都度読むので、まだ読んでいない組の書き換えた値が後で
# ブロックに渡り、find はその書き換えた値の組を返す（docs/decisions/2026-12-11-hash-ewo-find-rewrite.md）。
# Spinel は回す前の値のまま判定する。

# memo より大きい値の最初の組と memo。負の値の組に出会ったら memo のキーの値を 0 に書き換える
def find_rewrite(h, k)
  h.each_with_object(k).find { |kv, m| h[m] = 0 if kv[1] < 0; kv[1] > m }
end

h = { 1 => -1, 3 => 1, 2 => 9 }
p find_rewrite(h, 2)
p h
h = { 3 => 1, 2 => 9, 1 => -1 }
p find_rewrite(h, 2)
p h
h = { 1 => -1, 2 => 9, 3 => 5 }
p find_rewrite(h, 2)
p h
p find_rewrite({ 2 => -5, 1 => 1 }, 2)
