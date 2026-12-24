# 1つのオブジェクトだけのメソッド、トップレベルの self、undef した演算子
# （docs/decisions/2026-12-24-record-class-methods.md）。

class Clock
  attr_reader :hour
  def initialize(hour) = @hour = hour
  def show = "#{@hour}:00"
end

NOON = Clock.new(12)
def NOON.show = "noon (#{super})"

late = Clock.new(23)
def late.show = "late"
def late.next_day = Clock.new((hour + 1) % 24)

[NOON, late, Clock.new(8)].each { |c| puts c.show, c.class }
p NOON.class == Clock, Clock === late, late.next_day.hour

config = Object.new
def config.port = 8080
p config.port, config.class

begin
  Integer(config.port.to_s + "x")
rescue ArgumentError => e
  puts e.message
end

# main
p self
puts "#{self}", self.class
def main_too = self
p main_too.equal?(self), [self, 1]
x = self
p x.nil?, x.is_a?(Object), x.inspect

