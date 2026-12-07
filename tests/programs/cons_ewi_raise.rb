# spinel-refuses: Enumerator の each_cons に続く each_with_index を Spinel が断る
# each_cons の Enumerator を each_with_index で回し、ブロックが例外で抜けて rescue に来る仕様
# （docs/decisions/2026-12-07-cons-ewi-array-deep.md）。

def cons_ewi_raise(n, k, m)
  t = 0
  begin
    n.times.each_cons(k).each_with_index { |w, i| raise IndexError if i >= m; t += w[0] }
  rescue IndexError
  end
  t
end

p cons_ewi_raise(7, 3, 3), cons_ewi_raise(6, 2, 10), cons_ewi_raise(2, 3, 1), cons_ewi_raise(5, 2, 0)
