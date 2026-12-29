# spinel-bug: reports/2026-12-28-method-proc-parameters.md
# Method から作った Proc の parameters。メソッドを通して受け取った Method でも、元の引数の名前を答える
def same(x) = x
def add(left, right) = left + right
plus = same(5.method(:+)).to_proc
p plus.parameters
p plus.call(2)
sum = same(method(:add)).to_proc
p sum.parameters, sum.call(1, 2)
