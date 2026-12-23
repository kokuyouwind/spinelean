# Ruby が暗黙に呼ぶフック inherited・method_added・singleton_method_added・extended と、クラスの本体の文
# （docs/decisions/2026-12-23-class-hooks.md）。呼ぶ時点と、その時点で見えるメソッドを確かめる

# inherited は `class C < P` の直後、本体より前に呼ばれる
class Plugin
  @registry = []

  def self.registry = @registry

  def self.inherited(sub)
    super
    puts "inherited #{sub} < #{sub.superclass} by #{self}"
    # まだ本体の run は定義されていない
    puts sub.new(0).run
    Plugin.registry << sub
  end

  def initialize(n)
    @n = n
  end

  def run = "#{self.class.name} runs #{@n}"
end

class Csv < Plugin
  puts "body of #{self}"
  def run = "csv: " + super
end

class Json < Plugin
end

class Json5 < Json
  def run = "json5"
end

puts Plugin.registry.size
Plugin.registry.each { |k| puts k.new(3).run }

# 下のクラスのフックから、上のクラスのフックを super で呼ぶ
$log = []

class A
  def self.inherited(k)
    super
    $log << "A<#{k}"
  end
end

class B < A
  def self.inherited(k)
    super
    $log << "B<#{k}"
  end
end

class C < B; end
class D < A; end
p $log

# method_added は、フックを定義した後の def・attr_* のたびに呼ばれ、下のクラスの def でも呼ばれる
class Watch
  def early = 0

  def self.method_added(m)
    @names ||= []
    @names << m
  end

  def self.singleton_method_added(m)
    puts "singleton #{m}"
  end

  def self.names = @names
  def a = 1
  attr_accessor :z
  def initialize; end

  private

  def hidden = 2
end

class Watch2 < Watch
  def b = 2
end

p Watch.names, Watch2.names

# extended はモジュールを extend した後に呼ばれる。フックの中でモジュールのメソッドを呼べる
module Ext
  def self.extended(base)
    puts "extended #{base.name}"
    base.boot(1)
  end

  def boot(n)
    @boot = n
    puts "boot #{self} #{@boot}"
  end

  def label = "label:" + name
end

class E
  extend Ext
  puts label
end

puts E.label

# 本体の文は、書いた順に、そこまでの定義だけを見る
class Order
  def v = 1
  puts new.v
  LIST = [1]
  def self.add(x) = LIST << x
  add 2
  add 3
  def v = LIST.size
  puts new.v
  @y = 3
  @y += 1
  puts @y if @y > 3
end

puts Order.new.v
