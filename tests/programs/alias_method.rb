# alias と alias_method（docs/decisions/2026-12-07-alias-gvar.md）: その時点のメソッドの本体を新しい名前に写す。
# 定義し直したときの挙動は alias_redefine.rb。仕様の証明は lean/SpinelSem/Specs/AliasMethod.lean
def fact(n)
  n <= 1 ? 1 : n * fact(n - 1)
end
alias factorial fact

class Counter
  attr_reader :n

  def initialize
    @n = 0
  end

  def incr(k = 1)
    @n += k
    self
  end
  alias add incr
  alias_method :plus, :incr

  def each_twice
    yield @n
    yield @n
  end
  alias_method :both, :each_twice
end

module Twice
  def twice(x)
    x * 2
  end
  alias_method :double, :twice
end

class Box
  include Twice
end

p factorial(5)
c = Counter.new
c.incr.add(2).plus(3)
p c.n
c.both { |v| p v }
p Box.new.double(21)
