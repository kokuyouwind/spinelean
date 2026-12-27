# spinel-bug: reports/2026-12-27-hash-merge-block-ivar.md
# ブロックのある merge も、受け手の @x を写す（docs/decisions/2026-12-27-core-reopen-forms.md）
class Hash
  def mark(v) = (@mark = v)
  def marked = @mark
end

h = { a: nil }
h.mark(1)
p h.merge({ b: 1 }).marked
p h.merge({ b: 1 }) { 3 }.marked
