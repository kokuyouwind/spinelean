# spinel-bug: reports/2026-12-07-rev-with-index-break.md
# n.times の Enumerator をブロックつきの with_index(1) で回す（docs/decisions/2026-12-07-times-stops.md）。
# Spinel は rev_wsum が break せずに回り終わると NotImplementedError で止まる。

# 添字つきの和: x に添字（1 から）を掛けて足す。添字が m を越えたら IndexError で抜ける
def twsum(n, m)
  t = 0
  begin
    n.times.with_index(1) { |x, i| raise IndexError if i > m; t += x * i }
  rescue IndexError
  end
  t
end

# reverse_each で包んだ n.times を with_index(1) で回し、添字が m を越えたら break で抜ける
def rev_wsum(n, m)
  t = 0
  n.times.reverse_each.with_index(1) { |x, i| break if i > m; t += x * i }
  t
end

p twsum(5, 10)
p twsum(5, 3)
p twsum(0, 2)
p twsum(4, 0)
p rev_wsum(5, 10)
p rev_wsum(5, 2)
p rev_wsum(0, 1)
