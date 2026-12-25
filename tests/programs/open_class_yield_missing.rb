# 開いた String・Integer にも、CRuby の組み込みのメソッドにもない名前の、ブロックつきの呼び出し。
class String
  def pass(a) = yield(a)
end

class Integer
  def twice = yield(self * 2)
end

p "a".pass(1) { |x| x }, 3.twice { |x| x }
begin
  "a".nothing(1) { |x| x }
rescue NoMethodError => e
  puts e.message
end
begin
  3.nothing { |x| x }
rescue NoMethodError => e
  puts e.message
end
