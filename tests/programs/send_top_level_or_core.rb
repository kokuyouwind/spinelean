# `o.send(:result)` は、受け手のクラスが同じ名前の組み込みのメソッドを持てばそちらを、なければトップレベルの def を呼ぶ
# （docs/decisions/2026-12-27-runtime-calls.md）。
def result = :top
def helper(x) = [:helper, x]

done = begin
  [1].each.tap(&:next).next
rescue StopIteration => e
  e
end
[done].each { |o| p o.send(:result) }
p 5.send(:helper, 2)
