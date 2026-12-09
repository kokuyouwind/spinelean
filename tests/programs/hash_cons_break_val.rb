# Hash の each_cons(k) を直接ブロックつきで呼び、ブロックの中で窓を each で回す。内の each は値を持つ break で抜け、
# 外はその値を使う。抜ける条件は組の値と 0、キーと値を比べ、足すのは組のキーか、キーと値の積（docs/decisions/2026-12-10-hash-cons-break-val.md）。

# 窓ごとに、前から組のキーを足し、値が負の組に来たらその値を break で返す。返った値も足す
# （回し切ると each は窓の配列を返すので足さない）
def hash_cons_break_neg(h, k)
  t = 0
  h.each_cons(k) do |w|
    x = w.each { |kv| break kv[1] if kv[1] < 0; t += kv[0] }
    t += x if x.is_a?(Integer)
  end
  t
end

# 窓ごとに、前から組のキーと値の積を足し、キーと値が等しい組に来たらそのキーを break で返す。返ったキーも足す
def hash_cons_break_prod(h, k)
  t = 0
  h.each_cons(k) do |w|
    x = w.each { |kv| break kv[0] if kv[0] == kv[1]; t += kv[0] * kv[1] }
    t += x if x.is_a?(Integer)
  end
  t
end

p hash_cons_break_neg({ 1 => 2, 5 => -4, 3 => 6, 7 => -8, 9 => 1 }, 2), hash_cons_break_neg({ 1 => 2, 3 => 4 }, 3)
p hash_cons_break_neg({}, 2), hash_cons_break_neg({ 10 => 1, 20 => -300, 30 => 3, 40 => 4 }, 3)
p hash_cons_break_prod({ 1 => 2, 3 => 3, 4 => -5, 6 => 6 }, 2), hash_cons_break_prod({ 2 => 2 }, 2)
p hash_cons_break_prod({ 1 => 1, 2 => 3, 5 => 7 }, 1), hash_cons_break_prod({ 2 => 3, 4 => 5, 6 => 7, 8 => 8 }, 3)
