# Hash の each_with_object(memo)（ブロックなし）の Enumerator の select・uniq のブロックを break か例外で抜けても、Hash の
# 「動いている each の数」は戻る。戻っていなければ、そのあとの新しいキーの追加は RuntimeError になる
# （docs/decisions/2026-12-09-select-uniq-restore.md）。

# 値が memo より大きい組を集める。負の値に出会ったら break で nil を返す。そのあと memo をキーにして 0 を足す
def select_break_add(h, k)
  r = h.each_with_object(k).select { |kv, m| break nil if kv[1] < 0; kv[1] > m }
  h[k] = 0
  r
end

# 値が memo より大きい組を集める。負の値に出会ったら IndexError で抜けて nil のまま。そのあと memo をキーにして 0 を足す
def select_raise_add(h, k)
  r = nil
  begin
    r = h.each_with_object(k).select { |kv, m| raise IndexError if kv[1] < 0; kv[1] > m }
  rescue IndexError
  end
  h[k] = 0
  r
end

# キーが memo より大きいかどうかで分けて1つずつ残す。負の値に出会ったら break で nil を返す。そのあと memo をキーにして 0 を足す
def uniq_break_add(h, k)
  r = h.each_with_object(k).uniq { |kv, m| break nil if kv[1] < 0; kv[0] > m }
  h[k] = 0
  r
end

# キーが memo より大きいかどうかで分けて1つずつ残す。負の値に出会ったら IndexError で抜けて nil のまま。そのあと memo をキーにして 0 を足す
def uniq_raise_add(h, k)
  r = nil
  begin
    r = h.each_with_object(k).uniq { |kv, m| raise IndexError if kv[1] < 0; kv[0] > m }
  rescue IndexError
  end
  h[k] = 0
  r
end

h = { 1 => 5, 2 => 1, 3 => 7 }
p select_break_add(h, 4)
p h.size
p select_break_add({ 1 => 5, 2 => -1 }, 4)
p select_raise_add({ 1 => 5, 2 => 1, 3 => 7 }, 4)
p select_raise_add({ 1 => 5, 2 => -1 }, 4)
g = { 1 => 5, 4 => 1, 3 => 7 }
p uniq_break_add(g, 2)
p g.size
p uniq_break_add({ 1 => 5, 2 => -1 }, 2)
p uniq_raise_add({ 1 => 5, 4 => 1, 3 => 7 }, 2)
p uniq_raise_add({ 1 => 5, 2 => -1 }, 2)
p uniq_raise_add({}, 2)
