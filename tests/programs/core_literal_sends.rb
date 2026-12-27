# Object に足したメソッドを、名前を書いた send で呼ぶ（docs/decisions/2026-12-27-core-reopen-forms.md）
class Object
  def twice = [yield(self), yield(self)]
  def label(n) = [n, nil?]
end

p 5.public_send(:twice) { |x| x + 1 }, nil.send(:twice, &:to_a)
p [3, nil, "a"].map { |x| x.__send__("label", 2) }
