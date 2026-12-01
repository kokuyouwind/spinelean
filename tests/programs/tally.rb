# 段階17（Hash）の目標プログラム。定理は lean/SpinelSem/HashExamples.lean。docs/decisions/2026-12-01-hash.md

# 要素ごとに、出てきた回数を数える（キーは最初に出てきた順）
def tally(xs)
  counts = Hash.new(0)
  xs.each { |x| counts[x] += 1 }
  counts
end

# Hash の値の合計
def total(h)
  sum = 0
  h.each { |k, v| sum += v }
  sum
end

# キーがあればその値、なければ d
def count_of(h, k, d)
  if h.key?(k)
    h[k]
  else
    d
  end
end

t = tally([3, 1, 3, 2, 3, 1])
puts t.size
puts t[3]
puts t[1]
puts t[7]
puts total(t)
puts count_of(t, 2, -1)
puts count_of(t, 9, -1)
puts t.keys[0]
puts t.fetch(4)
