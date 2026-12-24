# 条件・繰り返し・式・メソッドの中の def と class（docs/decisions/2026-12-24-dynamic-definitions.md）
$step = 1

def attempt
  yield
rescue NameError, ArgumentError => e
  "#{e.class}: #{e.message}"
end

class Shape
  def name = "shape"
  def area(scale = 1) = scale

  if $step > 5
    def name = "never"
  end

  begin
    def corners = 0
  ensure
    $step += 1
  end
end

class Square < Shape
  if $step == 2
    def corners = 4
    def self.kind = :flat
  else
    def corners = -1
  end
end

p Shape.new.name, Shape.new.corners, Square.new.corners, Square.kind

# 開き直しが動くまでは、前の定義か、上のクラスの定義
3.times do |i|
  p [i, Square.new.name, Square.new.area(2)]
  if i == 1
    class Square
      def name = "square of #{super}"
      def area(scale = 1, *more) = [scale * 4, more]
    end
  end
end

# 条件の中だけのクラス
if $step == 2
  class Circle < Shape
    attr_reader :radius

    def initialize(radius) = @radius = radius
    def name = "circle #{@radius}"
  end
end
p Circle.new(3).name, Circle.new(4).radius, Circle.new(5).corners

unless $step == 2
  class Ghost
    def name = "ghost"
  end
end
puts attempt { Ghost.new.name }

# まだ動いていない def
def late_definition
  def late(n) = "late #{n}"
end
puts attempt { late(1) }
p late_definition
puts attempt { late(2) }

# 式の中の定義の値は、名前の Symbol
list = [(def helper = :first), helper, (def helper = :second), helper]
p list
swap = -> { def helper(n) = [:third, n] }
p attempt { helper }
swap.call
puts attempt { helper }
p helper(7)

# 本体に rescue の付いたクラス
class Loader
  def before = :before
  raise ArgumentError, "stop" if $step == 2
  def after = :after
rescue ArgumentError
  puts "stopped in #{name}"
end
p Loader.new.before
puts attempt { Loader.new.after }
