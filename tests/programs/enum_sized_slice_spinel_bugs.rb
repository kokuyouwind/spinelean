# size を定義して Enumerable を include したクラスの each_slice・each_cons（意味論は CRuby に合わせる。docs/decisions/2026-12-16-struct-regexp-string-rest.md）
# spinel-bug: reports/2026-12-16-enum-slice-size.md
class Bag
  include Enumerable
  def initialize(n, s)
    @n = n
    @s = s
  end
  def each
    i = 0
    while i < @n
      yield i
      i += 1
    end
    self
  end
  def size
    puts "size"
    @s
  end
end
b = Bag.new(5, 2)
b.each_slice(3) { |x| p x }
b.each_cons(3) { |x| p x }
c = Bag.new(5, 0)
c.each_slice(2) { |x| p x }
d = Bag.new(4, -1)
d.each_slice(3) { |x| p x }
d.each_cons(3) { |x| p x }
e = Bag.new(3, nil)
e.each_cons(2) { |x| p x }
