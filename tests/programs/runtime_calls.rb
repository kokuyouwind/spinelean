# 名前と、渡すブロックが、動かすときに決まる呼び出し（docs/decisions/2026-12-27-runtime-calls.md）。
class Box
  attr_reader :a

  def initialize(a) = @a = a
  def twice = yield(@a) + yield(@a + 1)
  def held(x = 0, &b) = b ? b.call(x) : :none
  def note(x) = [:note, x, @a]
end

def pass_on(o, m, *a, &b) = o.__send__(m, *a, &b)
def ask(o, m, *a) = o.public_send(m, *a)

def try
  yield
rescue StandardError => e
  p e.class, e.message
end

p pass_on([3, 1, 2], :map) { |x| x * 2 }
p pass_on([3, 1, 2], "select", &:odd?)
p pass_on({ a: 1, b: 2 }, :map) { |k, v| [v, k] }
p pass_on([1, 2, 3], :inject, 10) { |s, x| s + x }
p pass_on(Box.new(5), :twice, &:succ)
p pass_on(Box.new(5), :held, 7), pass_on(Box.new(5), :held, 7, &:to_s)
p pass_on(Box.new(5), :twice, &lambda { |x| x * 3 })
%i[size first last].each { |m| p ask([4, 5], m) }
p ask(7, :+, 1), ask("ab", "upcase"), ask(Box.new(1), :note, 2)
try { ask(Box.new(1), :nope) }
try { ask(4, "nope") }
try { ask([1], :first, 1, 2) }
try { pass_on([1], :map, &3) }

f = method(:pass_on)
p f.call([1, 2], :sum)
