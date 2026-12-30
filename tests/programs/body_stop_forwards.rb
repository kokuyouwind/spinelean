# `(...)` で渡す先が、同じ def の中で定義される（docs/decisions/2026-12-30-class-body-stops.md）

def outer(*args)
  def helper(...) = target(...)
  def target(a, b = 0) = [a, b]
  [1].each { args = args.map { |x| x + 1 } }
  args
end

p outer(1, 2)
p helper(3, 4), helper(5)
