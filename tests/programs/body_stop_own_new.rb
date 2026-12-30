# 自作の new のあるクラスを、値にして作り、`respond_to?` で尋ねる（docs/decisions/2026-12-30-class-body-stops.md）

class Thing
  attr_reader :v

  def initialize(*a) = @v = a
  def self.new(*a) = a.empty? ? :none : super
end

class Part < Thing
end

def show(x) = x.respond_to?(:v) ? [x.class, x.v] : x

k = [Thing, Part][ARGV.size + 1]
p show(k.new), show(k.new(1, 2))
p [Thing, Part].map { |c| show(c.new(0)) }
