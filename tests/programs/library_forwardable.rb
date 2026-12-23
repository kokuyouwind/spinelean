# def_delegators・def_delegator と、Monitor（docs/decisions/2026-12-23-library-rewrite.md）
require "forwardable"
require "monitor"

class Stack
  extend Forwardable
  def_delegators :@items, :size, :empty?, :push
  def_delegator :@items, :last, :top

  def initialize
    @items = []
    @lock = Monitor.new
  end

  def replace_top(v)
    @lock.synchronize do
      @items.pop
      @lock.synchronize { push(v) }
    end
    self
  end
end

s = Stack.new
p s.empty?
s.push(1)
s.push(2)
p s.size, s.top
p s.replace_top(5).top, s.size
