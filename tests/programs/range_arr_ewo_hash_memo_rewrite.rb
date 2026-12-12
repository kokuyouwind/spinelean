# memo が Hash の each_with_object の Enumerator で、ブロックが同じキーに2度以上書く形（docs/decisions/2026-12-12-ewo-enumr-hash-memo-rewrite.md）。
# キーがどれも違う形（range_arr_ewo_hash_memo.rb）を、キーが値の余りで、あるキーの組は値だけを置き換える形に広げる

# Range の値の k で割った余りをキーにして memo に足していき、t より大きい値を足したら止まる（any? が true）。先に負の値に出会ったら
# break で nil を返す。最後に memo の組の数（足した値の数と k の小さいほう）を返す
def range_mod_until(lo, up, k, t)
  m = {}
  (lo..up).each_with_object(m).any? { |x, w| break nil if x < 0; w[x % k] = x; x > t }
  m.size
end

# 要素の偶奇ごとに既定値 0 の memo で数え、同じ偶奇の要素が前にもあった要素を数える。先に負の要素に出会ったら break で -1 を返す
def parity_seen_count(xs)
  m = Hash.new(0)
  xs.each_with_object(m).count { |x, w| break -1 if x < 0; r = x % 2; w[r] += 1; w[r] > 1 }
end

# 要素の 3 で割った余りをキーにして memo に足していき、余りが 3 通りそろった位置を返す（find_index）。先に負の要素に出会ったら
# break で nil を返す
def all_residues_index(xs)
  m = {}
  xs.each_with_object(m).find_index { |x, w| break nil if x < 0; w[x % 3] = x; w.size == 3 }
end

# 要素の偶奇をキーにして memo に足していき（後の要素が前の要素を置き換える）、t より大きい要素を足したら止まって組 [x, memo] を返す
# （find）。先に負の要素に出会ったら break で nil を返す
def parity_last_find(xs, t)
  m = {}
  xs.each_with_object(m).find { |x, w| break nil if x < 0; w[x % 2] = x; x > t }
end

p range_mod_until(1, 9, 3, 20)
p range_mod_until(1, 9, 4, 2)
p range_mod_until(-1, 5, 3, 2)
p range_mod_until(5, 1, 3, 0)
p parity_seen_count([3, 1, 4, 1, 6])
p parity_seen_count([3, 9, -1, 7])
p parity_seen_count([])
p all_residues_index([3, 6, 1, 4, 2])
p all_residues_index([3, 6, 9])
p all_residues_index([1, -2, 3])
p parity_last_find([1, 3, 2, 4, 9], 5)
p parity_last_find([1, 3], 5)
p parity_last_find([1, -2, 8], 5)
p parity_last_find([], 5)
