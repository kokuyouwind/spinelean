# 段階18: ブロックの中で受け手を書き換える select と Hash の map（CRuby の読み方。docs/decisions/2026-12-01-map-select-sum.md）
# 配列の select はブロックの後で要素を読み直す（rb_ary_elt。範囲の外なら nil）。Spinel も同じ
xs = [1, 2, 3]
a = xs.select { |x| xs[0] = 9 if x == 1; true }
puts a.size
puts a[0]
zs = [1, 2, 3]
c = zs.select { |x| zs.pop if x == 2; true }
puts c.size
ws = [1, 2, 3]
d = ws.select { |x| ws.pop; ws.pop; ws.pop; true }
puts d.size
puts d[0] == nil
# Hash の map は値の書き換えを後の回で見る
h = {1 => 2, 3 => 4}
m = h.map { |k, v| h[3] = 40 if k == 1; v }
puts m[1]
puts h.size
