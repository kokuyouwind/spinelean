# 段階114: 先に1つ next した Range の each の Enumerator を select で回し、ブロックの中の同じ Enumerator の next が最後の回で
# StopIteration を起こす形（docs/decisions/2026-12-06-select-exc.md）。i 回目のブロックの e.next は i + 1 番目の値を返すので、
# t には隣どうしの差（1）が足されていく。最後の回の e.next が StopIteration を起こすと select もその例外で止まり、rescue に来る。

# 隣どうしの差の和（lo <= hi なら hi - lo、空の Range なら 0）
def range_gap_sum(lo, hi)
  e = (lo..hi).each
  t = 0
  begin
    e.next
    e.select { |x| t += e.next - x }
  rescue StopIteration
  end
  t
end

p range_gap_sum(1, 5)
p range_gap_sum(-2, 7)
p range_gap_sum(3, 3)
p range_gap_sum(5, 1)
