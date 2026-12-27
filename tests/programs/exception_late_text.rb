# 例外の to_s が読む値を、例外を作った後で変える（docs/decisions/2026-12-27-core-inheritance-review.md）
module Counted
  def count(n) = @count = n
end

class Retried < StandardError
  include Counted
  def initialize(count) = (super("retry"); @count = count)
  def to_s = "count=#{@count}"
end

e = Retried.new(1)
puts e.message
e.count(2)
puts e.message
e.instance_variable_set(:@count, 3)
puts e.message, e.to_s
p e
