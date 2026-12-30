# モジュールの initialize を呼ぶ super（docs/decisions/2026-12-30-block-and-file-stops.md）

module Setup
  def initialize(a, b = 2)
    @a = a
    @b = b + extra
    super()
  end

  def extra = 5
  def show = [@a, @b, @c]
end
class One
  include Setup
  def initialize(x)
    super(x + 1)
    @c = x
  end
end
class Two
  include Setup
  def initialize(a, b)
    @c = 1
    super
  end
end
class Three
  include Setup
end
class Four < Two
  def initialize(q) = super(q, 9)
end
class Five
  include Setup
  def initialize = super(1, 2, 3)
end

p One.new(1).show, Two.new(3, 4).show, Three.new(7).show, Four.new(8).show
begin
  Five.new
rescue ArgumentError => e
  p e.message
end
