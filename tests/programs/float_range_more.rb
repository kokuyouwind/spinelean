# 段階98: Float の Range の残り（docs/decisions/2026-12-05-float-range-more.md）
# minmax、cover? に Range を渡す形、始まりが Integer で終わりが Float の Range の繰り返し

INF = 1.0 / 0

# minmax（CRuby の range_minmax は min と max を呼ぶ）
p (1.0..2.0).minmax
p (1..2.5).minmax
p (2.0..1.0).minmax
p (1.0..1.0).minmax
begin
  p (1.0...2.0).minmax
rescue TypeError => e
  puts "TypeError: #{e.message}"
end

# cover? に Range を渡す（include?・=== は要素として比べるので false）
p (1.0..2.0).cover?(1.0...2.5)
p (1.0..2.0).cover?(1.5...3.0)
p (1.0...2.0).cover?(1.0..2.0)
p (1.0..2.0).cover?(2.0...2.0)
p (1.0..2.0).cover?(1.5..1.0)
p (1..2).cover?(1.0..2.0)
p (1..2).cover?(1...2.5)
p (1..2).cover?(0.5..1.5)
p (1..3).cover?(1.5...3.0)
p (1.0..2.0).include?(1.0..1.5)
p (1.0..2.0) === (1.0..1.5)
p (1..2).include?(1.0..1.5)
p (1..2) === (1.0..1.5)

# 始まりが Integer で終わりが Float の Range は Integer を渡して繰り返す
(1..2.5).each { |i| p i }
(1...3.0).each { |i| p i }
p (1..3.0).each { }
p (1..2.5).map { |i| i * 2 }
p (-1..-1.5).map { |i| i }
p (-2..-0.5).to_a
p (0..-0.5).to_a
p (1...4.0).select { |i| i.odd? }
p (1..4.5).filter { |i| i > 2 }
p (1..4.5).reject { |i| i > 2 }
p (1..4.5).count { |i| i.even? }
p (1..4.5).inject { |a, i| a * i }
p (1..2.5).each_with_index { |i, j| p [i, j] }
p (1..3.5).each_with_object([]) { |i, a| a << i * 10 }
p (1..3.5).find { |i| i > 1 }
p (1..3.5).any? { |i| i > 3 }
p (1..3.5).group_by { |i| i.odd? }
p (1..3.5).min_by { |i| -i }
p (1..3.5).each_slice(2).to_a
p (1..3.5).filter_map { |i| i * 2 if i.odd? }
p (1..3.5).partition { |i| i.odd? }
p (1..3.5).take_while { |i| i < 3 }
p (1..2.5).uniq
p (1..2.5).tally
p (1..2.5).include?(2)
e = (1..2.5).each
p e.next
p e.next
p((1..INF).each { |i| break i * 10 if i > 3 })
