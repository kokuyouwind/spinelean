# Object に足したメソッドは、method_missing を持つクラスの値も持つ
class Object
  def tap2
    yield self
    self
  end

  def mark = :mark
end

class Prox
  def initialize(t) = @t = t
  def method_missing(n, *a, &b) = @t.send(n, *a, &b)
  def respond_to_missing?(n, all = false) = n == :size
end

x = Prox.new([3, 1])
p x.tap2 { |o| o << 2 }.equal?(x)
p x.size, x.mark, x.first
p x.respond_to?(:mark), x.respond_to?(:size), x.respond_to?(:nope)
