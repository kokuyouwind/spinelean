# クラスの本体の prepend（docs/decisions/2026-12-24-method-table.md）。モジュールのメソッドがクラスのものより先に呼ばれ、super でクラスのものに進む。

module Loud
  def say(x) = super.upcase + "!"
end

module Framed
  def self.prepended(base) = puts("prepended to #{base}")

  def say(x)
    "[" + super + "]"
  end

  def frame = "[]"
end

module Marked
  def mark = "*"
  def kind = "marked"
end

class Animal
  def say(x) = "animal #{x}"
end

class Dog < Animal
  prepend Loud
  prepend Framed
  prepend Marked

  KIND = "dog"
  def say(x) = "dog " + super
  def kind = KIND
end

class Puppy < Dog
  def say(x) = "small " + super
end

d = Dog.new
puts d.say("hi"), d.kind, d.frame, d.mark, Dog::KIND
p d.class, d.is_a?(Marked), Animal.new.is_a?(Marked)
puts Puppy.new.say("yo")
puts Animal.new.say("hm")

module NotNegative
  def initialize(n)
    super(n < 0 ? 0 : n)
  end
end

class Level
  def self.make(n) = new(n)
  prepend NotNegative
  attr_reader :n
  def initialize(n) = @n = n
end

p Level.make(3).n, Level.make(-3).n
