# トップレベルに同じ名前の def があっても、組み込みの値は自分の public のメソッドを持つ
# （docs/decisions/2026-12-29-blockless-enumerable.md）
def sum(*) = nil
def zork(*) = nil

e = [1, 2].each
p [e, 5, [3]].map { |v| v.respond_to?(:sum) }
p [e, 5, [3]].map { |v| v.respond_to?(:zork) }
p e.respond_to?(:next), e.chain([3]).respond_to?(:next)
# 尋ねる名前が動かすまで決まらないとき
%i[sum zork].each { |n| p [e, 5, [3], { a: 1 }, "x", 1..2, nil, :a, 2.5].map { |v| v.respond_to?(n) } }
