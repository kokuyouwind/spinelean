# 段階19: inject・count のブロックの break・next と、ブロックの中で配列を書き換える場合
ys = [1, 2, 3, 4]
puts ys.inject(0) { |a, x| break a * 100 if x == 3; a + x }
puts ys.inject(0) { |a, x| next a if x == 2; a + x }
puts ys.count { |x| break 42 if x == 3; true }
zs = [1, 2, 3]
puts zs.inject { |a, x| zs.push(9) if zs.size < 5; a + x }
puts zs.size
ws = [1, 2, 3, 4]
puts ws.count { |x| ws.push(1) if ws.size < 6; x == 1 }
puts ws.size
vs = [5, 6, 7]
puts vs.inject { |a, x| vs.pop; a + x }
puts [5].inject { |a, x| 1000 }
puts [5].inject(3) { |a, x| a - x }
puts (1..4).reduce { |a, x| a - x }
puts (1...1).inject(7) { |a, x| a - x }
