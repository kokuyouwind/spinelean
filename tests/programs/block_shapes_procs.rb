# 必須でない引数を持つ Proc を、配列や Hash に入れて、数の違う呼び方で使う（docs/decisions/2026-12-29-block-shapes.md）
class Rules
  def initialize = @table = {}
  def rule(name, &body)
    @table[name] = body
    self
  end
  def run(name, *values) = @table[name].call(*values)
  def each_rule(&block) = @table.each { |name, body| block.call(name, body) }
end

rules = Rules.new
rules.rule(:price) { |amount, rate = 10, *notes| [amount * rate, notes] }
rules.rule(:pair) { |(a, b), c = 0| [a, b, c] }
rules.rule(:last) { |*xs, x| [xs, x] }
p rules.run(:price, 3), rules.run(:price, 3, 5), rules.run(:price, 3, 5, :gift, :fast), rules.run(:price, [4, 2])
p rules.run(:pair, [1, 2]), rules.run(:pair, [1, 2], 3), rules.run(:pair, 7)
p rules.run(:last, 1, 2, 3), rules.run(:last, [8, 9]), rules.run(:last)
rules.each_rule { |name, body| p [name, body.lambda?, body.call([5, 6])] }

# lambda は数を数える
checks = { size: lambda { |x, y = 1| [x, y] } }
p checks[:size].call(1)
begin
  checks[:size].call(1, 2, 3)
rescue ArgumentError => e
  puts e.message
end
p [[1, 2], [3]].map(&proc { |x, y = :none| [x, y] })
