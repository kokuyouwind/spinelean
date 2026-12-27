# 開いた Array・String・Hash の @x が、dup と merge では写り、ほかの作り方では写らない（docs/decisions/2026-12-27-core-reopen-forms.md）
class String
  def mark(v) = (@mark = v)
  def marked = @mark
end
class Array
  def mark(v) = (@mark = v)
  def marked = @mark
end
class Hash
  def mark(v) = (@mark = v)
  def marked = @mark
end
s = +"s"
s.mark(1)
t = s.dup
u = s + ""
p s.marked, t.marked, u.marked, "s".marked, "s" == s
t.mark(3)
p s.marked, t.marked
a = [1, nil]
a.mark(:a)
p a.marked, a.dup.marked, a.compact.marked, (a + []).marked, a.compact!.marked
h = { a: nil }
h.mark(:h)
p h.merge.marked, h.compact.marked, h.dup.marked, h.to_h.marked, h.select { true }.marked, h.reject { false }.marked, h.sort_by { |k, v| 1 }.marked
k = nil
p (k.merge(1) rescue "nm")
