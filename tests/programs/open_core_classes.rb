# 組み込みのクラスを開いて足したメソッド（docs/decisions/2026-12-23-core-class-rewrite.md）
module Tools
  def third = self[2]
end

class Array
  include Tools

  def second = self[1]
  def each_twice
    each { |x| yield x; yield(x) }
    size
  end

  alias old_size size
  alias_method :extent, :old_size
  def size = old_size + 100
  def sz2 = helper * 2
  alias sz3 sz2

  private

  def helper = size
end
class NilClass
  def second = :nilsecond
end
class Object
  def kind = "obj"
end
class Hash
  def kind(x = 1) = "hash#{size}"

  private def secret(x) = x
  def open_secret = secret(4) + size
end

# 前からあるメソッドを置き換える
class String
  def reverse = "<#{upcase}>"
end

p [1, 2].second, nil.second
x = [[3, 4], nil]
p x.map(&:second)
p x.first&.second
x[0].each_twice { |v| p v }
p 3.kind, {a: 1}.kind, x.first.kind
p [1, 2, 3].third, [1].size, [1, 2].sz2, [1].sz3, [1].old_size, [2, 2].extent
x = {a: 1}
p x.open_secret, x.size
a, *b = [1, 2, 3]
p a, b, [[1, 2, 3]].map(&:size)
p "ab".reverse, [1, 2].reverse, ["x"].map(&:reverse)
