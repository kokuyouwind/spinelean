# クラスの関数を Method の値にして呼ぶメソッドの仕様の題材
class Tax
  def self.with_tax(n) = n + n / 10
end

def total(n) = Tax.method(:with_tax).call(n)

p total(200), total(55)
