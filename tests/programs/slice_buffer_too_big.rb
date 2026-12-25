# known-diff: buffer-allocation（CRuby は長さ n の配列の場所を先に取るので、size のない受け手の大きな n は ArgumentError。Spinel は場所を取らない）
class Pair
  include Enumerable

  def each
    yield 1
    yield 2
  end
end

def report
  p yield
rescue ArgumentError => e
  puts e.message
end

report { Pair.new.each_slice(2**60).to_a }
report { Pair.new.each_cons(2**62).to_a }
report { ("a".."c").each_slice(2**60).to_a }
report { Pair.new.each_slice(2**20).to_a }
report { (1..3).each_slice(2**60).to_a }
