# 合わなかったパターンの例外の文に入る、オブジェクトの `inspect`（docs/decisions/2027-01-01-object-show-order-keys.md）
class K
  attr_reader :n
  def initialize(n) = @n = n
  def ==(o) = o.is_a?(K) && n == o.n
  def inspect = "K#{n}"
end
def t
  yield
  puts "matched"
rescue NoMatchingPatternError => e
  puts e.message
end
t { [K.new(1)] => [*, 5, *] }
t { K.new(4) => Integer }
t { { a: K.new(1) } => Integer }
t { case [K.new(1), 2]; in Integer then 1; end }
t { [K.new(1)] => [K] }
