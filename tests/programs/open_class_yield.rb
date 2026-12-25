# 開いた Integer・Float・String に足した、yield するメソッドを、ブロックつきで呼ぶ。
class String
  def pass(a) = yield(a)

  def each_pair_of(n)
    i = 0
    while i + n <= length
      yield self[i, n], i
      i += n
    end
    self
  end
end

class Integer
  def thrice
    yield self
    yield self + 1
    yield self + 2
  end

  def maybe = block_given? ? yield(self) : :none
end

class Float
  def half = yield(self / 2)
end

s = +"rr"
r = "a".pass(s) do |v|
  Integer("q")
rescue ArgumentError
  v
end
r << "1"
p s, r.equal?(s)
p("abcdef".each_pair_of(2) { |t, i| puts "#{i}:#{t}" })
4.thrice { |x| p x }
p 5.maybe, 5.maybe { |x| x * 2 }
p 3.0.half { |x| x + 1 }
