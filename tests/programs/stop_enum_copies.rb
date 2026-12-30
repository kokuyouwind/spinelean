# 空なら写しを返す each の Enumerator と、値の数が文面からわからない Enumerator（docs/decisions/2026-12-30-block-and-file-stops.md）

class Items
  include Enumerable
  def initialize(a) = @a = a

  def each
    return to_enum(:each) unless block_given?
    return self.dup if @a.empty?
    @a.each { |x| yield x }
    self
  end
end

e = Items.new([1, 2, 3]).each
p e.next, e.next, e.to_a
p Items.new([]).each { }.class
