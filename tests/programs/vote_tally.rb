# 段階46: 組み込みの Array・Hash の Enumerable のメソッド（定理の対象。lean/SpinelSem/Specs/VoteTally.lean）
votes = ["ruby", "lean", "ruby", "tla", "ruby", "lean"]
counts = votes.tally
p counts
ranked = counts.sort_by { |name, n| -n }
p ranked
p counts.max_by { |name, n| n }
p votes.group_by { |v| v.length }
p votes.uniq
p votes.find_index("tla")
p counts.any? { |name, n| n > 2 }
pairs = 0
votes.each_cons(2) { |w| pairs += 1 if w[0] == w[1] }
p pairs
p (1..6).partition { |i| i.odd? }
