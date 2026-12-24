# 組み込みと同じ名前のメソッドと、引数のある to_s（docs/decisions/2026-12-25-own-names.md）
module Loud
  def puts(text) = "#{text}!"
  def twice(text) = [puts(text), puts(text)]
end

class Logger
  include Loud
  attr_accessor :p

  def initialize(level) = @p = level
  def raise(by = 1) = @p += by
  def print(*items) = "print #{items.size}"
  def equal?(other) = p == other.p
  def new(level = 0) = Logger.new(level)
  alias object_id p
end

class Quiet < Logger
  def print(*items) = "(#{super})"
end

log = Logger.new(2)
log.raise(3)
log.p += 1
p log.p, log.print(1, 2), log.twice("a"), log.equal?(Logger.new(6)), log.new(9).p, log.object_id
p Quiet.new(1).print, [log, Quiet.new(4)].map(&:p), log.send(:print, 1)
[log, 7].each do |x|
  p x.p
rescue NoMethodError => e
  p e.message
end

class Length
  def initialize(cm) = @cm = cm
  def to_s(unit = "cm") = "#{@cm}#{unit}"
end

two = Length.new(2)
puts two, two.to_s("m"), "#{two}", [two, 5].join("-")
