# 段階21: 配列の to_s・inspect・puts・式展開と、入れ子のコレクションの表示（docs/decisions/2026-12-01-show-collections.md）
a = [1, "x", nil, true, false, 2.5, 1..3, 4...6]
puts a
puts a.to_s
puts a.inspect
puts "v=#{a}"
puts []
puts [[]].to_s
puts [[1, [2]], [], 3]
puts [[nil], nil]
h = {1 => [1, 2], "k" => {2 => "y"}}
puts h
puts h.inspect
puts [h, [nil]].to_s
puts [h, 7]
puts ["a\nb", "c\n", "#{1}#\{x}\t\"q\"\\"].inspect
puts ["a\nb", "c\n"]
puts [1.0 / 0, 0.0 / 0, -0.0, 1e100, 1.5e-7].to_s
puts 5.inspect, "q\"".inspect, nil.inspect, true.inspect, false.inspect, 2.5.inspect, (1..2).inspect
puts nil.to_s.length, true.to_s, false.to_s, "s".to_s, (1...2).to_s
d = [1, 2]
e = [d, d]
puts e.to_s
puts e
s = d.to_s
d.push(3)
puts s
puts d.inspect.length
puts [1, 2].to_s + "!"
