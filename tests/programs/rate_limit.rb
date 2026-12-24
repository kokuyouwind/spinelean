# クラス自身の代入のメソッド `def self.x=(v)` と、クラスが定義する `!`。
# 割引率を変える式の値は、代入のメソッドの返す値ではなく、渡した値になる。
class Rate
  def self.percent=(value)
    @percent = value > 50 ? 50 : value
    :stored
  end

  def self.percent = @percent
end

class Stock
  def initialize(left) = @left = left

  def ! = @left == 0
end

def change_rate(n) = (Rate.percent = n)

def sold_out?(stock) = !stock

p change_rate(30), Rate.percent
p change_rate(80), Rate.percent
p sold_out?(Stock.new(0)), sold_out?(Stock.new(4)), sold_out?(nil)
