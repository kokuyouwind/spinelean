# puts は、引数と要素を1つ書くごとに次の to_ary を呼ぶ（docs/decisions/2026-12-27-value-dependent-arity.md）
class Pair
  def initialize(a) = @a = a
  def to_ary = (puts "t"; [@a, 2])
end
w = Pair.new(1)
puts w, [w], 4
puts [w, 5, [w]]
puts w
class Wrong
  def to_ary = 5
end
begin
  puts [1, [w], Wrong.new, 3]
rescue TypeError => e
  puts e.message
end
puts []
puts w, []
puts [[], w]
p(puts(w))
es = []
puts es
puts es, w
puts [nil, w]

# 自分を含む配列を返す to_ary
class Loop
  def initialize
    @a = [1]
    @a << @a
  end

  def to_ary
    puts "t"
    @a
  end
end
puts Loop.new, 2
