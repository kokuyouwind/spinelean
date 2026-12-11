# Hash の each_with_object(memo)・each_with_index・each.with_index(o)（ブロックなし）の Enumerator の find。ブロックは受け手の
# Hash を書き換えないので、見つけた組は呼び出しの前の Hash の組そのもの（docs/decisions/2026-12-11-hash-ewi-ewo-find-pairs.md）。

# memo より大きい値の最初の組と memo
def ewo_find(h, k)
  h.each_with_object(k).find { |kv, m| kv[1] > m }
end

# 値が番号より大きい最初の組と番号
def ewi_find(h)
  h.each_with_index.find { |kv, i| kv[1] > i }
end

# 値が番号（o から数える）と等しい最初の組と番号
def wi_find(h, o)
  h.each.with_index(o).find { |kv, i| kv[1] == i }
end

h = { 1 => -1, 3 => 1, 2 => 9 }
p ewo_find(h, 2)
p ewo_find(h, 9)
p ewo_find({}, 0)
p ewi_find(h)
p ewi_find({ 5 => 0, 6 => 1 })
p wi_find(h, 1)
p wi_find({ 4 => 3, 5 => 4 }, 3)
p wi_find(h, -1)
p h
