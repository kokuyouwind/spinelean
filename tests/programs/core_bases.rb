# Range と BasicObject を継承したクラス（docs/decisions/2026-12-24-core-bases.md）
class Blank < BasicObject
  attr_accessor :size

  def greet = "hello"
end

blank = Blank.new
blank.size = 3
puts blank.greet, blank.size
begin
  blank.class
rescue NoMethodError => e
  puts e.message
end

class Week < Range
  def initialize(first)
    super(first, first + 6)
  end

  def each
    super { |day| yield day if day.odd? }
  end
end

week = Week.new(3)
p week.map { |day| day * 10 }
p week.cover?(4), week.is_a?(Range), week.end

