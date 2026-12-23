# クラスの関数の継承・super・self と、クラスごとのインスタンス変数（docs/decisions/2026-12-23-class-hooks.md）

class A
  @count = 0

  def self.label = "A"
  def self.make(n) = new(n)
  def self.show(n) = "#{self}:#{n}"
  def self.count = @count

  def self.inc
    @count = (@count || 0) + 1
  end

  def self.default = @default ||= make(7)
  def initialize(n) = @n = n
  def n = @n
  def kind = self.class.label
end

class B < A
  def self.label = "B" + super
  def self.show(n) = "b" + super(n + 1)
end

class C < B
  def self.label = "C" + super
end

p [A, B, C].map { |k| k.new(1).kind }
p [A, B, C].map(&:label)
puts A.show(1), B.show(1), C.show(1)
p B.make(2).class, C.make(3).n

# @count・@default は A と B で別のもの
A.inc
A.inc
B.inc
p A.count, B.count, C.count
p A.default.class, B.default.class, B.default.n

# クラスの値を受け手にした呼び出し
k = C
puts k.show(5)
p k.make(6).kind

# extend したモジュールのメソッドも継承され、super で呼べる
module Hi
  def hi(n) = "#{name} hi #{n}"
end

module Loud
  def hi(n) = super + "!"
end

class D
  extend Hi
  extend Loud
  extend Hi
  def self.bye = hi(0) + " bye"
end

class E < D
  def self.hi(n) = "<" + super(n + 1) + ">"
end

puts D.hi(1), E.hi(1), E.bye
