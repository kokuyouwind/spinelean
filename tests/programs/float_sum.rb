# 段階20: Float の sum（Kahan-Babuska の補正つき）。docs/decisions/2026-12-01-each-with-index.md
puts [0.1, 0.2, 0.3].sum
puts [1, 0.1, 0.2, 0.3].sum
puts [1, 2, 0.5, 3].sum
puts [1, 0.5, 2].sum(10)
puts [1e100, 1.0, -1e100].sum
puts [3.0, 1e100, -1e100].sum
puts [0.1, 0.2, 0.3].sum { |v| v * 2 }
puts [1, 2, 3].sum { |x| x * 0.1 }
puts (1..3).sum { |x| x * 0.1 }
puts (1..3).sum(0.0) { |x| x * 0.1 }
puts (1..3).sum { |x| x == 2 ? 1e100 : (x == 3 ? -1e100 : 1.0) }
h = {1 => 0.1, 2 => 0.2, 3 => 0.3}
puts h.sum { |k, v| v }
puts h.sum(0.0) { |k, v| v }
# NaN と無限大は補正しない
puts [1e308, 1e308, -1e308].sum
puts [1.0 / 0, -1.0 / 0].sum
puts [0.0 / 0, 1.0].sum
puts [1.0, 0.0 / 0].sum
puts [1.0 / 0, 1.0].sum
# Integer から始めるので -0.0 は 0.0 になる
puts [-0.0].sum
puts [-0.0, -0.0].sum
# 大きい Integer は double にしてから足す
puts [9007199254740993, 0.5].sum
puts [0.5, 9007199254740993].sum
puts [0.25, 0.5].sum.to_s.length
