# メソッドの一覧（docs/decisions/2026-12-24-method-table.md）。答えは、ファイルの定義だけで決まる。

module Walks
  def walk = "walk"
end

class Animal
  include Walks
  def name = "animal"
  def eat = "eat"

  private

  def secret = 1
end

class Cat < Animal
  def name = "cat"
  attr_accessor :age
  def self.create = new

  unless method_defined?(:eat)
    def eat = "never"
  end
end

p Cat.instance_methods(false).sort
p Animal.instance_methods(false).sort
p Walks.instance_methods
p Cat.method_defined?(:walk), Cat.method_defined?(:fly), Cat.method_defined?(:walk, false)
p Animal.private_instance_methods(false), Animal.private_method_defined?(:secret)
p Cat.singleton_methods
puts Cat.create.eat

class Cat
  def fly = "fly"
end
p Cat.method_defined?(:fly), Cat.instance_methods(false).size
