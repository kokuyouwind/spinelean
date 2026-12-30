# next で進める Enumerator と、出力や定義をするほかのメソッドの Enumerator
class Box
  def initialize = @a = [1, 2]
  def walk
    return to_enum(:walk) unless block_given?
    puts "walk"
    @a.each { |x| yield x }
  end
  def step
    return to_enum(:step) unless block_given?
    yield 7
    yield 8
  end
end
b = Box.new
p b.walk.to_a
e = b.step
p e.next, e.next
p b.walk { |x| x }
