# 受け取った Proc・lambda・Symbol を、Enumerable のクラスのメソッドに & で渡す形
class Shelf
  include Enumerable

  def initialize(items) = @items = items

  def each
    @items.each { |x| yield x }
  end
end

def map_of(v, f) = v.map(&f)

shelf = Shelf.new([3, 1, 2])
p map_of(shelf, proc { |x| x * 10 })
p map_of(shelf, lambda { |x| x + 1 })
p map_of(shelf, :to_s)
