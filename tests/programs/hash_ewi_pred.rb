# spinel-bug: reports/2026-12-01-hash-map-add-key.md
# Hash の each_with_index・each.with_index(o)（ブロックなし）の Enumerator の count・find_index・any?。ブロックの2つの引数は
# 組の配列と番号（docs/decisions/2026-12-11-hash-ewi-pred.md）。

# 値が番号より大きい組の数
def ewi_count(h)
  h.each_with_index.count { |kv, i| kv[1] > i }
end

# 値が番号より大きい最初の組の位置
def ewi_find_index(h)
  h.each_with_index.find_index { |kv, i| kv[1] > i }
end

# 値が番号と等しい組があるか。先に負の値に出会ったら k をキーに足そうとして RuntimeError になり、nil のまま。
# そのあと k をキーにして 0 を足す
def ewi_any_add(h, k)
  r = nil
  begin
    r = h.each_with_index.any? { |kv, i| h[k] = 1 if kv[1] < 0; kv[1] == i }
  rescue RuntimeError
  end
  h[k] = 0
  r
end

# 値が番号（o から数える）と等しい組の数
def wi_count(h, o)
  h.each.with_index(o).count { |kv, i| kv[1] == i }
end

# 値が番号（o から数える）より小さい最初の組の位置
def wi_find_index(h, o)
  h.each.with_index(o).find_index { |kv, i| kv[1] < i }
end

# 値が番号（o から数える）と等しい組があるか
def wi_any(h, o)
  h.each.with_index(o).any? { |kv, i| kv[1] == i }
end

h = { 1 => 0, 3 => 5, 2 => 9 }
p ewi_count(h)
p ewi_find_index(h)
p ewi_find_index({ 5 => 0, 6 => 1 })
p ewi_any_add({ 1 => 3, 2 => -1, 3 => 2 }, 7)
g = { 1 => 3, 2 => 1, 3 => -1 }
p ewi_any_add(g, 7)
p g
p wi_count(h, 4)
p wi_count({}, 0)
p wi_find_index({ 1 => 5, 2 => 0 }, 2)
p wi_find_index(h, -1)
p wi_any(h, 4)
p wi_any({ 1 => 2 }, 3)
p h
