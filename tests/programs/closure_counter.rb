# クロージャがカウンタを共有する（BalasRuby 段階8の目標。docs/decisions/2026-11-30-proc.md）
# 仕様の証明: lean/SpinelSem/Specs/ClosureCounter.lean
def make_counter(start)
  count = start
  [proc { |d| count = count + d }, proc { count }]
end

def apply_each(xs, &f)
  i = 0
  while i < xs.size
    f.call(xs[i])
    i = i + 1
  end
  xs.size
end

pair = make_counter(10)
inc = pair[0]
get = pair[1]
inc.call(5)
inc.call(7)
puts get.call
apply_each([1, 2, 3], &inc)
puts get.call
total = 0
apply_each([4, 5]) { |v| total = total + v * v }
puts total
other = make_counter(100)
other[0].call(1)
puts other[1].call
puts get.call
