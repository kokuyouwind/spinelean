# `==` が途中で例外を投げたり、探している配列を読んだりする `Array#delete`。消した要素の後ろは、比べながら前に詰まる
class Bomb
  def initialize(n) = @n = n
  attr_reader :n
  def ==(o)
    raise ArgumentError, "x" if @n == 9
    @n == o.n
  end
end
xs = [[Bomb.new(1)], [Bomb.new(2)], [Bomb.new(3)], [Bomb.new(9)], [Bomb.new(4)]]
begin
  xs.delete([Bomb.new(1)])
rescue ArgumentError
  p xs.size, xs.map { |x| x[0].n }
end
ys = [[Bomb.new(2)], [Bomb.new(1)], [Bomb.new(9)], [Bomb.new(4)]]
begin
  ys.delete([Bomb.new(1)])
rescue ArgumentError
  p ys.size, ys.map { |x| x[0].n }
end
class Peek
  def initialize(n, l) = (@n = n; @l = l)
  attr_reader :n
  def ==(o)
    p @l.map { |x| x[0].n }
    @n == o.n
  end
end
zs = []
[1, 2, 1, 3].each { |n| zs << [Peek.new(n, zs)] }
p zs.delete([Peek.new(1, zs)]).size, zs.size
class Shown
  def initialize(n) = @n = n
  attr_reader :n
  def ==(o)
    p [:eq, @n]
    @n == o.n
  end
end
as = [[Shown.new(1)], [Shown.new(2)], [Shown.new(3)]].freeze
begin
  as.delete([Shown.new(1)])
rescue => e
  p e.class
end
begin
  as.delete([Shown.new(3)])
rescue => e
  p e.class
end
p as.delete([Shown.new(5)])
