# spinel-refuses: 固定した版の Spinel は配列・Range・Hash の each_with_index の Enumerator に each_cons を重ねた呼び出しを受けつけない
# 配列・Range・Hash の each_with_index の Enumerator に each_cons を重ねた Enumerator で、ブロックが窓の先頭の [値, 番号] の配列
# （Hash では [組の配列, 番号]）を書き換えてから読む（docs/decisions/2026-12-13-enumr-cons-head-mutate.md）。窓の先頭の値は次の窓に
# 入らないので、書き換えは次の窓にも元の配列・Hash にも届かない

# 窓の先頭の値を窓の最後の値に書き換え、それが t より大きい窓があるか（any?）。
# 先に最初の値が負の窓に出会ったら break で nil を返す
def arr_ewi_cons_head_any(xs, k, t)
  xs.each_with_index.each_cons(k).any? { |s| break nil if s[0][0] < 0; s[0][0] = s.last[0]; s[0][0] > t }
end

# Range の窓の先頭の値を窓の最後の値に書き換え、それが t より大きい窓を数える（count）
def range_ewi_cons_head_count(lo, up, k, t)
  (lo..up).each_with_index.each_cons(k).count { |s| s[0][0] = s.last[0]; s[0][0] > t }
end

# Hash の窓の先頭の組を窓の最後の組に書き換え、その値が u の窓の位置を返す（find_index）。
# 先に最初の番号が t より大きい窓に出会ったら break で nil を返す
def hash_ewi_cons_head_index(h, k, u, t)
  h.each_with_index.each_cons(k).find_index { |s| break nil if s[0][1] > t; s[0][0] = s.last[0]; s[0][0][1] == u }
end

# Hash の窓の先頭の組を窓の最後の組に書き換え、その値が t より大きい窓を数える（count）
def hash_ewi_cons_head_count(h, k, t)
  h.each_with_index.each_cons(k).count { |s| s[0][0] = s.last[0]; s[0][0][1] > t }
end

xs = [3, 1, 4, 1, 5]
ys = [3, 9, -1, 7]
h = { 1 => 5, 2 => 8, 3 => 2, 4 => 9 }
p arr_ewi_cons_head_any(xs, 2, 4)
p arr_ewi_cons_head_any(xs, 3, 5)
p arr_ewi_cons_head_any(ys, 2, 99)
p range_ewi_cons_head_count(1, 6, 2, 3)
p range_ewi_cons_head_count(5, 9, 3, 6)
p hash_ewi_cons_head_index(h, 2, 9, 5)
p hash_ewi_cons_head_index(h, 2, 9, 1)
p hash_ewi_cons_head_count(h, 2, 4)
p hash_ewi_cons_head_count(h, 3, 4)
p xs
p h
