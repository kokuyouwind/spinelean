# Enumerable のクラスが自分で定義したメソッドは、渡した Proc を `&b` でそのまま受け取る
class E
  include Enumerable
  def each
    yield 1
  end
  def map(&b)
    return :none unless b
    [:own, b.call(5)]
  end
end
class F < E
  def map(&b) = [:f, super]
end
def f(o, &b) = o.map(&b)
p f(E.new, &->(x) { x + 1 })
p f(F.new) { |x| x + 2 }
p f(E.new)
p f([1, 2]) { |x| x * 3 }
p f(E.new, &:to_s)
