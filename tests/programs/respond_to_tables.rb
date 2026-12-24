# `respond_to?` の、クラスそのもの・実行時に決まる名前・2つめの引数・自分で定義した答え（docs/decisions/2026-12-24-respond-to.md）
def helper = 1

class Base
  attr_accessor :size
  def self.make = new
  def shown = 1

  private def hidden = 2
  protected def shared = 3
end

class Child < Base
  include Comparable
  def <=>(other) = 0
  public def hidden = 4
end

class Ghost
  def respond_to_missing?(name, all) = name == :boo || super
  def ask(name) = respond_to?(name)
end

class Picky
  def respond_to?(name, all = false) = name.to_s.start_with?("p") || super
end

module Tool
  module_function

  def run = :run
end

Pair = Struct.new(:left)

p Base.respond_to?(:make), Base.respond_to?(:shown), Tool.respond_to?(:run), Integer.respond_to?(:sqrt), Math.respond_to?(:sqrt), Pair.respond_to?(:members)

NAMES = [:shown, "size=", :hidden, :shared, :clamp, :helper, :nope]
[Base.new, Child.new, Base].each do |x|
  puts NAMES.map { |name| "#{x.respond_to?(name)}/#{x.respond_to?(name, true)}" }.join(" ")
end

[Ghost.new, Picky.new, Pair.new(1), 3, "s", nil, [1], /a/, 1..2, KeyError.new("k")].each do |x|
  puts %i[boo push left= key source upcase +].map { |name| x.respond_to?(name) ? 1 : 0 }.join
end
p Ghost.new.ask(:boo), Ghost.new.ask(:foo)
# 上のクラスより先に、下のクラスの答えを調べる
[NoMethodError.new("m"), NameError.new("n"), KeyError.new("k"), RuntimeError.new("r")].each do |e|
  puts %i[args receiver name key message].map { |name| e.respond_to?(name) ? 1 : 0 }.join
end
