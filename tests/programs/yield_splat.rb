# 段階5: 配列1つを、引数が2つ以上のブロックに yield すると要素に分解される（CRuby も Spinel も同じ）
class Pair
  def run
    yield [5, 6]
  end

  def run3
    yield [7]
  end

  def run_one
    yield [8, 9]
  end
end

Pair.new.run { |a, b| puts a; puts b }
Pair.new.run3 { |a, b| puts a; puts b == nil }
Pair.new.run_one { |a| puts a.size }
