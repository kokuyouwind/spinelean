# 名前を渡す inject・reduce（docs/decisions/2026-12-24-inject-names.md）
class Step
  attr_reader :n

  def initialize(n) = @n = n
  def join(other) = Step.new(@n * 10 + other.n)
end

def fold(xs, op) = xs.inject(op)
def fold_from(xs, seed, op) = xs.reduce(seed, op)
def rest(xs, *args) = xs.reduce(*args)

def kind
  yield
rescue TypeError, ArgumentError, NoMethodError => e
  [e.class, e.message]
end

p [12, 18, 24].inject(:gcd), (1..4).reduce(2, :lcm), [Step.new(1), Step.new(2), Step.new(3)].inject(:join).n
p fold([1, 2, 3], :+), fold([12, 18], :gcd), fold(%w[a b c], "+"), fold([], :*), fold([7], :nope)
p fold_from([1, 2, 3], 10, :-), fold_from({ a: 1 }, [], :+), fold_from([{ a: 1 }, { b: 2 }], {}, :merge)
p rest([2, 3], :*), rest([2, 3], 5, :*)
p kind { fold([1, 2], 3) }, kind { fold([1, "a"], :+) }
p kind { rest([1, 2]) }, kind { rest([1, 2], 0, :+, 3) }
