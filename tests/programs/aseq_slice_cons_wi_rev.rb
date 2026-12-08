# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# ブロックなしの step が作る ArithmeticSequence の each_slice(k)・each_cons(k) の Enumerator の with_index(1) を reverse_each で回す
# （docs/decisions/2026-12-08-aseq-slice-cons-wi-rev.md）。組は後ろの区切り・窓から順に [区切り, 位置] で来る。

# lo.step(up, sp) の後ろの区切りから長さを足し、位置 i が m を下回ったら IndexError で抜ける
def aseq_slice_wi_rev(lo, up, sp, k, m)
  t = 0
  begin
    lo.step(up, sp).each_slice(k).with_index(1).reverse_each do |s, i|
      raise IndexError if i < m
      t += s.length
    end
  rescue IndexError
  end
  t
end

# lo.step(up, sp) の後ろの窓から長さを足し、位置 i が m を下回ったら break で抜ける
def aseq_cons_wi_rev(lo, up, sp, k, m)
  t = 0
  lo.step(up, sp).each_cons(k).with_index(1).reverse_each do |w, i|
    break if i < m
    t += w.length
  end
  t
end

p aseq_slice_wi_rev(1, 10, 3, 2, 2), aseq_slice_wi_rev(10, 1, -3, 3, 0), aseq_slice_wi_rev(5, 4, 1, 2, 1)
p aseq_slice_wi_rev(0, 20, 2, 4, 2), aseq_slice_wi_rev(1, 3, 1, 1, 9)
p aseq_cons_wi_rev(1, 10, 3, 2, 2), aseq_cons_wi_rev(10, 1, -3, 3, 0), aseq_cons_wi_rev(5, 4, 1, 2, 1)
p aseq_cons_wi_rev(0, 20, 5, 3, 3), aseq_cons_wi_rev(2, 3, 1, 3, 1)
