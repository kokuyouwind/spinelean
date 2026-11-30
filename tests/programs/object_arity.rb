# 段階3: initialize の引数の数が合わなければ ArgumentError（それまでの出力は残る）
class Pair
  def initialize(a, b)
    @a = a
    @b = b
  end
end
puts 1
Pair.new(1)
puts 2
