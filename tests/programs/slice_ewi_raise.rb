# spinel-refuses: Enumerator の each_slice に続く each_with_index を Spinel が断る
# each_slice の Enumerator を each_with_index で回し、ブロックが例外で抜けて rescue に来る仕様
# （docs/decisions/2026-12-07-rev-deep-slice.md）。

def slice_ewi_raise(n, k, m)
  t = 0
  begin
    n.times.each_slice(k).each_with_index { |s, i| raise IndexError if i >= m; t += s.length }
  rescue IndexError
  end
  t
end

p slice_ewi_raise(7, 2, 2), slice_ewi_raise(7, 3, 10), slice_ewi_raise(0, 2, 1), slice_ewi_raise(5, 2, 0)
