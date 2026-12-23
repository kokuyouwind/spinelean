# モジュールのフック self.included（docs/decisions/2026-12-23-class-hooks.md）
# `base.extend(K)`・`base.include(K)`・`base.class_eval do ... end` は、そのクラスの本体に書いたのと同じに読む

module Tracked
  LIST = []

  def self.included(base)
    puts "#{self} included in #{base}"
    LIST << base.name
    base.extend(ClassMethods)
    base.track(:init)
  end

  module ClassMethods
    def track(x)
      @log ||= []
      @log << x
      self
    end

    def log = @log

    def inherited(k)
      super
      puts "#{k} inherits #{self}"
    end
  end

  def note(x) = self.class.track(x)
end

class A
  include Tracked
  track :body
  def hi = note(:hi)
end

class B
  include Tracked
end

class C < B; end

A.new.hi
p A.log, B.log, C.log
p Tracked::LIST
p A.include?(Tracked), A < Tracked, A <= A

# class_eval のブロックの中の def と attr_accessor
module Stateful
  def self.included(b)
    b.class_eval do
      attr_accessor :state

      def reset = (self.state = 0)
    end
  end
end

class Machine
  include Stateful
  def initialize = reset
end

m = Machine.new
m.state += 5
p m.state

# フックの中の文は、extend・include の前後で見えるものが違う
module Steps
  def self.included(b)
    puts "first"
    b.extend(K)
    puts "then #{b.tag}"
    b.include(I)
    puts "last #{b.new.i}"
  end

  module K; def tag = "tag of #{self}"; end
  module I; def i = 1; end
end

class S
  include Steps
end

# `include X, Y` は Y を先に入れる
module X
  def self.included(b) = puts("X #{b}")
  def who = "X"
end

module Y
  def self.included(b) = puts("Y #{b}")
  def who = "Y"
end

class XY
  include X, Y
  puts new.who
end

class YX
  include X
  puts new.who
  include Y
  puts new.who
end
