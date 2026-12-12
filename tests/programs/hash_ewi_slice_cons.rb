# spinel-refuses: 固定した版の Spinel は Hash の each_with_index の Enumerator に each_slice・each_cons を重ねた呼び出しを受けつけない
# Hash の each_with_index の Enumerator に each_slice・each_cons を重ねた Enumerator で、区切り・窓の中の組と番号を読み、break で抜ける
# （docs/decisions/2026-12-12-hash-ewi-slice-cons.md）。窓の後ろの組（s[1]）も読む

# Hash の [組, 番号] を k 個ずつに区切り、区切りの最初の組の値がその番号より大きい区切りがあるか（any?）。
# 先に最初の組の値が t より小さい区切りに出会ったら break で nil を返す
def hash_ewi_slice_any(h, k, t)
  h.each_with_index.each_slice(k).any? { |s| break nil if s[0][0][1] < t; s[0][0][1] > s[0][1] }
end

# 区切りの最初の組の値が t より大きい区切りを返す（find）。先に最初の組の値が負の区切りに出会ったら break で nil を返す
def hash_ewi_slice_find(h, k, t)
  h.each_with_index.each_slice(k).find { |s| break nil if s[0][0][1] < 0; s[0][0][1] > t }
end

# 長さ k の窓の2番目の組の値が最初の組の値より大きい窓を数える（count）。先に2番目の組の値が負の窓に出会ったら break で -1 を返す
def hash_ewi_cons_count_up(h, k)
  h.each_with_index.each_cons(k).count { |s| break -1 if s[1][0][1] < 0; s[0][0][1] < s[1][0][1] }
end

# 窓の2番目の組の値が u の窓の位置を返す（find_index）。先に2番目の組の番号が t より大きい窓に出会ったら break で nil を返す
def hash_ewi_cons_index(h, k, u, t)
  h.each_with_index.each_cons(k).find_index { |s| break nil if s[1][1] > t; s[1][0][1] == u }
end

h = { 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }
g = { 1 => 3, 2 => 9, 3 => -1, 4 => 7 }
f = { 1 => 0, 2 => 5, 3 => 1, 4 => 5 }
p hash_ewi_slice_any(h, 2, 0)
p hash_ewi_slice_any(f, 2, 0)
p hash_ewi_slice_any(f, 2, 1)
p hash_ewi_slice_find(h, 2, 3)
p hash_ewi_slice_find(g, 2, 99)
p hash_ewi_cons_count_up(h, 2)
p hash_ewi_cons_count_up(g, 3)
p hash_ewi_cons_index(h, 2, 4, 9)
p hash_ewi_cons_index(h, 3, 5, 2)
