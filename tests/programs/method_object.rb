# method(:name)（docs/decisions/2026-12-18-catch-throw-method.md）
def f(x); x * 10; end
m = method(:f)
puts m.call(2)
p m.arity
p m.name
p m.parameters
p m[3]
p m === 4
p m.(5)
p m.to_proc.lambda?
p m.to_proc.call(6)
p m.is_a?(Method)
p m.is_a?(Proc)
begin
  m.call(1, 2)
rescue ArgumentError => e
  p e.message
end

# &method(:f) は Method#to_proc の lambda を渡す
def apply(x, &b) = b.call(x)
p apply(5, &method(:f))

# 引数のないメソッド・2つのメソッド
def zero = 0
p method(:zero).call
p method(:zero).arity
def two(a, b) = a * b
t = method(:two)
p t.call(3, 4)
p t.arity
p t.parameters

# クラスの中の method(:g) は self のメソッド
class C
  def initialize(k); @k = k; end
  def g(a, b); a + b + @k; end
  def h; method(:g); end
end
p C.new(100).h.call(1, 2)
p C.new(1).h.name
