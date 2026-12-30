# 式の中で変える Range#each と、その Enumerator の next（docs/decisions/2026-12-30-block-and-file-stops.md）

class Range
  def each
    yield 9
    yield 8
  end
end

e = (1..3).map
p e.next, e.peek, e.next
