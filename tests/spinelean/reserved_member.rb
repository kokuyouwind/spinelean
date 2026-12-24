# 読めるが、意味論がクラスの定義を受け付けない（Ruby が暗黙に呼ぶ to_ary を定義している）プログラム
class Account
  def initialize(balance)
    @balance = balance
  end

  def to_ary
    [@balance]
  end
end

puts Account.new(10).to_ary.size
