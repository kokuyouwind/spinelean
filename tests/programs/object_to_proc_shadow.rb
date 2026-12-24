# ブロックの引数がメソッドの `&b` と同じ名前の形（docs/decisions/2026-12-24-implicit-conversions-2.md）

class K
  def to_proc = proc { |x| x * 2 }
end
def f(&b)
  [K.new].each { |b| p([1].map(&b)) }
end
f {}
