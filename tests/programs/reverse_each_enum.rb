# 段階115: ブロックなしの reverse_each の Enumerator と、Array 自身の reverse_each（CRuby の rb_ary_reverse_each）
# Array・Range・Hash の reverse_each はブロックなしなら Enumerator を返す。Array の reverse_each はブロックが配列を縮めると
# 新しい終わりから続ける（Spinel は範囲の外を読む。spinel_bug_array_reverse_each_shrink.rb）
a = [1, 2, 3]
e = a.reverse_each
p e.to_a
p e.map { |x| x * 10 }
p e.select { |x| x.odd? }
p e.reject { |x| x.odd? }
p e.filter_map { |x| x * 2 if x > 1 }
p e.each_with_index.to_a
p e.with_index(1).to_a
p e.first(2)
p e.include?(2)
p e.find { |x| x < 3 }
p e.sum
p e.inject { |s, x| s * 10 + x }
p e.each { |x| x }
p a.reverse_each { |x| x }
s = 0
a.reverse_each { |x| s = s * 10 + x }
p s
t = []
a.reverse_each { |x| t << x; break if x == 2 }
p t
r = (1..4).reverse_each
p r.to_a
p r.map { |x| x * x }
p r.next
p r.next
p (1...4).reverse_each.to_a
h = { 1 => 2, 3 => 4 }
p h.reverse_each.to_a
p h.reverse_each.map { |k, v| k + v }
words = ["a", "b", "c"]
p words.reverse_each.with_index.map { |w, i| w * (i + 1) }
