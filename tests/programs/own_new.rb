# クラスが自分で定義する new と allocate（docs/decisions/2026-12-24-own-new.md）。super は組み込みの new・allocate を呼ぶ。

class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x = x
    @y = y
  end

  def self.new(x, y = x)
    puts "new #{x} #{y}"
    super
  end

  def twin = self.class.new(y, x)
end

class Origin < Point
  def self.new = super(0)
end

pt = Point.new(3)
p pt.x, pt.y, pt.class
o = Origin.new
p o.x, o.class
p Point.new(1, 2).twin.x

# 作らずに、ほかの値を返す
class Even
  attr_reader :half
  def initialize(n) = @half = n / 2
  def self.new(n) = n.even? ? super : nil
end

p Even.new(8).half, Even.new(7)

class Plain
  attr_reader :n
  def initialize(n) = @n = n
end

[Even, Plain].each { |k| p k.new(4).class }

# initialize を動かさない allocate
class Counter
  attr_accessor :count

  def initialize(start)
    puts "initialize"
    @count = start
  end

  def self.empty
    c = allocate
    c.count = 0
    c
  end
end

c = Counter.empty
c.count += 1
p c.count, Counter.new(5).count, Counter.allocate.count

# 後で開き直して定義する new
class Plain
  def self.new(n) = super(n * 10)
end

p Plain.new(4).n
