# Hash の each_slice(k) を直接ブロックつきで呼び、ブロックの中で区切りを each で回す。内の each は値を持つ break で抜け、
# 外はその値を使う。抜ける条件は組のキーと値を比べる（docs/decisions/2026-12-10-hash-slice-break-val.md）。

# 区切りごとに、前から組の値を足し、キーが値より大きい組に来たらそのキーを break で返す。返ったキーも足す
# （回し切ると each は区切りの配列を返すので足さない）
def hash_slice_break_key(h, k)
  t = 0
  h.each_slice(k) do |s|
    x = s.each { |kv| break kv[0] if kv[0] > kv[1]; t += kv[1] }
    t += x if x.is_a?(Integer)
  end
  t
end

p hash_slice_break_key({ 1 => 2, 5 => 4, 3 => 6, 7 => 8, 9 => 1 }, 2), hash_slice_break_key({ 1 => 2, 3 => 4 }, 3)
p hash_slice_break_key({}, 2), hash_slice_break_key({ 4 => 1, 2 => 20, 30 => 3, 1 => 4000 }, 3)
