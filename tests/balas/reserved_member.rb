# 読めるが、意味論がクラスの定義を受け付けない（Ruby が暗黙に呼ぶ to_s を定義している）プログラム（段階33）
class Account
  def initialize(balance)
    @balance = balance
  end

  def to_s
    "balance: #{@balance}"
  end
end

puts Account.new(10).to_s
