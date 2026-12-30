# known-diff: buffer-allocation（CRuby は長さ n の配列の場所を先に取るので、size が個数を決めない受け手の大きな n は ArgumentError。Spinel は場所を取らない）
# `size` を定義していても nil を返すクラスの each_slice・each_cons（docs/decisions/2026-12-29-blockless-enumerable.md）
class Unsized
  include Enumerable
  def each; yield 1; yield 2; yield 3; end
  def size = nil
end

class Sized
  include Enumerable
  def each; yield 1; yield 2; yield 3; end
  def size = 3
end

def report
  p yield
rescue ArgumentError => e
  puts e.message
end

report { Sized.new.each_slice(2**60).to_a }
report { Sized.new.each_cons(2**60).to_a }
report { Unsized.new.each_slice(2).to_a }
report { Unsized.new.each_slice(2**60).to_a }
report { Unsized.new.each_cons(2**60).to_a }
report { Unsized.new.each_slice(2**60) { |x| p x } }
