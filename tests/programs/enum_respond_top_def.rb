# トップレベルに同じ名前の def があっても、Enumerator は自分の public のメソッドを持つ
# （docs/decisions/2026-12-29-blockless-enumerable.md）
def sum(*) = nil
def zork(*) = nil

e = [1, 2].each
p [e, 5, [3]].map { |v| v.respond_to?(:sum) }
p [e, 5, [3]].map { |v| v.respond_to?(:zork) }
p e.respond_to?(:next), e.chain([3]).respond_to?(:next)
