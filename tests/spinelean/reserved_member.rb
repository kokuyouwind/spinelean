# 読めるが、意味論がクラスの定義を受け付けない（Ruby が暗黙に呼ぶ to_hash を定義している）プログラム
class Pair
  def initialize(a, b)
    @a = a
    @b = b
  end

  def to_hash
    { a: @a, b: @b }
  end
end

puts Pair.new(1, 2).to_hash.size
