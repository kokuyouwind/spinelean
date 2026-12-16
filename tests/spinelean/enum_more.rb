# 残りの Enumerable のうち、意味論の対象外の形（ユーザーのクラスのブロックなしの each_slice。CRuby は Enumerator を返す）。
# bin/spinelean check が止まった行と理由を知らせることの確認
class Sized
  include Enumerable

  def initialize(xs)
    @xs = xs
  end

  def each
    @xs.each { |x| yield x }
    self
  end

  def size
    @xs.size
  end
end

s = Sized.new([3, 1, 2])
p s.sort_by { |x| -x }
p s.min_by { |x| x }
p s.each_slice(2).to_a
