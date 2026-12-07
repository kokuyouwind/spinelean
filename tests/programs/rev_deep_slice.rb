# reverse_each を2段重ねた Enumerator を each_slice・each_cons で区切って回し、ブロックが例外で抜けて rescue に来る仕様
# （docs/decisions/2026-12-07-rev-deep-slice.md）。

def rev2_slice_raise(lo, hi, k, m)
  t = 0
  c = 0
  begin
    (lo..hi).each.reverse_each.reverse_each.each_slice(k) { |s| raise IndexError if c >= m; t += s.length; c += 1 }
  rescue IndexError
  end
  t
end

def rev2_cons_raise(n, m)
  t = 0
  begin
    n.times.reverse_each.reverse_each.each_cons(2) { |w| raise IndexError if w[1] > m; t += w[0] * w[1] }
  rescue IndexError
  end
  t
end

p rev2_slice_raise(1, 7, 3, 2), rev2_slice_raise(1, 5, 2, 10), rev2_slice_raise(3, 1, 2, 1), rev2_slice_raise(-2, 2, 4, 0)
p rev2_cons_raise(6, 3), rev2_cons_raise(4, 10), rev2_cons_raise(1, 0)
