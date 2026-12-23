# 組み込みのクラスを開いて足したメソッドと、クラスの値・クラスの関数・クラスの本体の文を一緒に使う
class Object
  def kind = "obj"
end

class Array
  def second = self[1]
end

class Integer
  def double = self * 2
end

class A
  LIST = []
  @count = 0
  def self.add(k)
    @count += 1
    LIST << k
  end
  def self.count = @count.double
  attr_reader :n
  def initialize(n)
    @n = n.double
  end
  def kind = "a"
end

class B < A
  A.add(self)
end

class C < A
  A.add(self)
end

p A::LIST.second, A.count
p A::LIST.second.new(4).n
p A::LIST[0].new(1).class.new(2).n
[A, B, A.new(1), B.new(1), 3].each { |x| puts x.kind }
p A::LIST.second < A, B <= C
