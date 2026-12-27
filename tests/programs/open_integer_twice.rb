# Integer・String を何度か開いて、yield するメソッドを後の本体で足す形
class Integer
  def twice = self * 2
end

class String
  def shout = self + "!"
end

class Integer
  def thrice
    yield self
    yield self + 1
    yield self.twice
  end
end

class String
  def pass(n) = yield(self, n)
end

4.thrice { |x| p x }
x = 5
x.thrice { |v| puts "#{v}!" }
p [1, 2].map { |y| y.thrice { |z| z + 1 } }
puts "ab".pass(3) { |s, n| s * n }.shout
