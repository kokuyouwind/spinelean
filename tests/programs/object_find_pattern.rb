# find のパターンの `===` は、例外の文を作るときにもう一度は呼ばない（docs/decisions/2027-01-01-object-show-order-keys.md）
class M
  attr_reader :calls
  def initialize = @calls = 0
  def ===(o)
    @calls += 1
    o == 9
  end
end
def t
  yield
  puts "matched"
rescue NoMatchingPatternError => e
  puts e.message
end
m = M.new
t { [1, 2, 3] => [*, ^m, *] }
p m.calls
t { case [4, 5]; in [*, ^m, *] then 1; end }
p m.calls
p 1.step(10, by: 3), 1.step(to: 10, by: 3)
