# 段階46: 組み込みの Array・Range・Hash で Enumerable のメソッドを使う（docs/decisions/2026-12-02-builtin-enum.md）
# 組み込みのメソッドが扱わない名前は、意味論が段階44・45 の Enumerable の本体（each を呼ぶ）を使う
a = [5, 3, 8, 1]
p a.sort_by { |x| -x }
p a.min_by { |x| x % 4 }
p a.max_by { |x| x % 4 }
p a.group_by { |x| x % 2 }
p [1, 2, 2, 3, 3, 3].tally
p a.partition { |x| x > 3 }
p a.filter_map { |x| x * 2 if x.odd? }
p a.flat_map { |x| [x, x] }
a.each_cons(2) { |w| p w }
p a.find { |x| x > 4 }
p a.detect { |x| x > 100 }
p a.find_index { |x| x == 8 }
p a.find_index(1)
p a.any? { |x| x > 7 }
p a.all? { |x| x > 0 }
p a.none? { |x| x > 9 }
p a.collect { |x| x + 1 }
p a.find_all { |x| x.even? }
p [3, 1, 3, 2, 1].uniq
p a.take(2)
p a.entries
r = (1..6)
p r.sort_by { |x| -x }
p r.group_by { |x| x % 3 }
p r.tally
p r.partition { |x| x.even? }
r.each_slice(4) { |s| p s }
r.each_cons(5) { |s| p s }
p r.find { |x| x * x > 10 }
p r.min_by { |x| (x - 3).abs }
p r.to_a
p r.any? { |x| x > 5 }
p r.take_while { |x| x < 4 }
r.reverse_each { |x| p x }
h = { "a" => 3, "b" => 1, "c" => 2 }
p h.sort_by { |k, v| v }
p h.max_by { |k, v| v }
p h.min_by { |k, v| v }
p h.group_by { |k, v| v % 2 }
p h.find { |k, v| v == 1 }
p h.each_with_object([]) { |pair, acc| acc << pair[0] }
p h.inject(0) { |s, pair| s + pair[1] }
p h.to_a
p h.partition { |k, v| v > 1 }
p h.any? { |k, v| v > 2 }
p h.all? { |k, v| v > 2 }
h.each_with_index { |pair, i| p [pair, i] }
p h.flat_map { |k, v| [k, v] }
p h.first
p h.first(2)
p h.sum { |k, v| v }
p h.filter_map { |k, v| k if v > 1 }

a = [4, 9, 2, 7]
p a.sort_by { |x| break -1 if x == 2; x }
p a.min_by { |x| -x }
p a.max_by { |x| -x }
p [].min_by { |x| x }
p [].sort_by { |x| x }
p [nil, false].any?
p [nil, 1].any?
p [1, 2].all?
p [].none?
p [1, 1, 2].uniq
p a.take(0)
p a.find_index(7)
p a.find_index(100)
p a.member?(9)
p a.entries
p a.tally
p ["a", "b", "a"].tally
p a.group_by { |x| x > 4 ? "big" : "small" }
p a.partition { |x| x.odd? }
a.each_cons(3) { |w| p w }
p a.each_cons(5) { |w| p w }
p a.flat_map { |x| x }
p a.collect_concat { |x| [x, [x]] }
p a.filter_map { |x| x > 3 && x }
p a.find_all { |x| x > 3 }
p a.detect { |x| x.even? }
r = (1...5)
p r.to_a
p r.entries
p r.sort
p (5..1).to_a
p r.uniq
p r.to_h { |x| [x, x * x] }
p r.take(2)
p r.take_while { |x| x < 3 }
p r.each_slice(2) { |s| p s }
p r.reverse_each { |x| p x }
p (1..10).find_index(5)
p (1..10).find_index { |x| x * x > 20 }
p (1..4).min_by { |x| (x - 2) * (x - 2) }
p (1..4).max_by { |x| (x - 2) * (x - 2) }
p (1..3).flat_map { |x| [x, -x] }
p (1..6).each_cons(2) { |x| }
h = { 1 => "x", 2 => "yy", 3 => "zzz" }
p h.sort_by { |k, v| -k }
p h.min_by { |pair| pair[1].length }
p h.each_with_index { |pair, i| p [pair[0], i] }
p h.each_with_object({}) { |pair, acc| acc[pair[1]] = pair[0] }
p h.reduce(0) { |s, pair| s + pair[0] }
p h.inject { |s, pair| s }
p h.entries
p h.first
p h.first(1)
p h.take(2)
p h.find_index { |k, v| v == "yy" }
p h.find_all { |k, v| k > 1 }
p h.uniq { |k, v| v.length % 2 }
p h.each_slice(2) { |s| p s }
p h.reverse_each { |k, v| p k }
p h.collect { |k, v| v + k.to_s }
p h.none? { |k, v| v == "x" }
p h.each_cons(2) { |x| p x }
p h.take_while { |k, v| k < 3 }
p h.group_by { |k, v| v.length % 2 }
p h.partition { |k, v| k.odd? }
begin
  p a.each_cons(0) { |x| }
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue RuntimeError => e
  puts "RuntimeError: #{e.message}"
end
begin
  p a.take(-1)
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
rescue TypeError => e
  puts "TypeError: #{e.message}"
rescue RuntimeError => e
  puts "RuntimeError: #{e.message}"
end
