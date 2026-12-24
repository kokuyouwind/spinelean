# 打ち切りの印まで来たら、合計のかわりに -1 を返す（docs/decisions/2026-12-24-binary-keys-symbols.md）
def total_or_stop(xs, stop)
  xs.sum { |x| break -1 if x == stop; x }
end

p total_or_stop([3, 4, 5], 0)
p total_or_stop([3, 0, 5], 0)
p total_or_stop([], 0)
