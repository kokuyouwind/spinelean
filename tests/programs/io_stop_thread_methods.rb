# Thread に足したメソッド
class Thread
  def labeled(x) = "#{x} #{value}"
  def hand = yield(value)
end
t = Thread.new { 3 }
p t.labeled(1)
t.hand { |x| p x + 1 }
p [1, 2].map { |i| Thread.new { i * 2 } }.map { |u| u.labeled(0) }
