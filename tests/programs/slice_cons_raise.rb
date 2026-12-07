# n.times・Range の each の Enumerator（reverse_each で包んだものも）を each_slice・each_cons で区切って回し、
# ブロックが例外で抜けて rescue に来る仕様（docs/decisions/2026-12-07-slice-cons-raise.md）。

def slice_wi_raise(n, k, m)
  t = 0
  begin
    n.times.each_slice(k).with_index(1) { |s, i| raise IndexError if i > m; t += s.length }
  rescue IndexError
  end
  t
end

def rev_slice_raise(lo, hi, k, m)
  t = 0
  c = 0
  begin
    (lo..hi).each.reverse_each.each_slice(k) { |s| raise IndexError if c >= m; t += s.length; c += 1 }
  rescue IndexError
  end
  t
end

def rev_cons_raise(n, m)
  t = 0
  begin
    n.times.reverse_each.each_cons(2) { |w| raise IndexError if w[1] < m; t += w[0] * w[1] }
  rescue IndexError
  end
  t
end

p slice_wi_raise(7, 2, 2), slice_wi_raise(7, 3, 10), slice_wi_raise(0, 2, 1), slice_wi_raise(5, 2, 0)
p rev_slice_raise(1, 7, 3, 2), rev_slice_raise(1, 5, 2, 10), rev_slice_raise(3, 1, 2, 1), rev_slice_raise(-2, 2, 4, 0)
p rev_cons_raise(6, 2), rev_cons_raise(4, 0), rev_cons_raise(1, 0)
