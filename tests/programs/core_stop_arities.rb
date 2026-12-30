# 組み込みのクラスに書いた演算子の引数の数と、splat で渡す引数
class String
  def &(o, *r) = [self, o, r]
  def pair(a, *r) = [a, r]
end
class Names < Array
  def to_a(*r) = [size, r]
end
xs = [1, 2]
p "ab" & 1, "ab".&(1, 2), "ab".pair(0, *xs), Names.new([3]).to_a(*xs)
