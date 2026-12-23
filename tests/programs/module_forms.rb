# モジュールの本体に書く include・extend・module_function・クラス自身のインスタンス変数（docs/decisions/2026-12-23-module-rewrite.md）
module Named
  attr_reader :name

  def label = "<#{name}>"
end

# モジュールの中の include
module Greeting
  include Named

  def greet = "hello, #{label}"
end

class Person
  include Greeting

  def initialize(name)
    @name = name
  end
end

person = Person.new("miku")
puts person.greet, person.is_a?(Named)

module Calc
  module_function

  def twice(x) = add(x, x)

  def add(x, y)
    x + y
  end
end
puts Calc.twice(21)

module Tools
  extend self

  def shout(s) = decorate(s.upcase)

  private

  def decorate(s) = "#{s}!"
end
puts Tools.shout("go")

module Findable
  def find_all_by(key) = "find #{key}"
end

module Model
  def self.included(base)
    base.extend(ClassMethods)
  end

  module ClassMethods
    def table = "rows"
  end

  def save = "saved"
end

class User
  extend Findable
  include Model
end
puts User.find_all_by(:id), User.table, User.new.save

# クラス自身のインスタンス変数
class Counter
  @count = 0

  class << self
    attr_accessor :count

    def tick
      @count += 1
    end
  end
end
Counter.tick
Counter.tick
Counter.count += 10
puts Counter.count

module Registry
  @items = []

  def self.add(x)
    @items << x
  end

  def self.items = @items
end
Registry.add(1)
Registry.add(2)
p Registry.items

# ブロックを引数で受け取る each
class Bag
  include Enumerable

  def initialize(*xs)
    @xs = xs
  end

  def each(&block)
    @xs.each(&block)
    self
  end
end
p Bag.new(3, 1, 2).sort, Bag.new(1, 2).map { |x| x * 10 }
