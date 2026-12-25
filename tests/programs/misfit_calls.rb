# 組み込みのメソッドが受け取らない呼び出し（docs/decisions/2026-12-25-misfit-calls.md）: 開き直したクラスにしかないメソッド、個数の違う *x、
# キーワード引数を取る自作のメソッドを組み込みの値に呼ぶ形
class Integer
  def twice = self * 2
end

class Pair
  def set(a, b = 9) = [a, b]
  def tag(name, size:) = [name, size]
end

class Single
  def set(a) = [a]
end

def ask
  p yield
rescue NoMethodError, ArgumentError => e
  p e.message
end

[4, 1.5, "s", nil, [1]].each { |v| ask { v.twice } }
[[], [1], [1, 2], [1, 2, 3], (1..12).to_a].each do |xs|
  [Pair.new, Single.new].each { |o| ask { o.set(*xs) } }
  ask { Hash.new(*xs)[0] }
end
[Pair.new, "x", 7, nil].each { |v| ask { v.tag("t", size: 3) } }
