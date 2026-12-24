# 値を持つ例外クラス。initialize で決めた値を、捕まえた側が読む（docs/decisions/2026-12-24-implicit-conversions.md）
class Shortage < StandardError
  attr_reader :lack

  def initialize(lack)
    super("short by #{lack}")
    @lack = lack
  end
end

def withdraw(balance, amount)
  raise Shortage.new(amount - balance) if amount > balance

  balance - amount
end

def need(balance, amount)
  withdraw(balance, amount)
  0
rescue Shortage => e
  e.lack
end

p withdraw(10, 3), need(10, 3), need(3, 10)
begin
  withdraw(1, 5)
rescue StandardError => e
  puts "#{e.class}: #{e.message}"
end
