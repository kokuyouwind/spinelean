# 段階5: ブロックなしで呼んだメソッドの yield は LocalJumpError（CRuby も Spinel も同じ）
class Counter
  def run
    puts "before"
    yield 1
  end
end

c = Counter.new
c.run { |x| puts x }
c.run
puts "never"
