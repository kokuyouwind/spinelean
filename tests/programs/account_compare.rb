# 残高を同じクラスのオブジェクトにだけ見せる protected（docs/decisions/2026-12-24-visibility.md）。仕様は lean/SpinelSem/Specs/AccountCompare.lean

class Account
  def initialize(balance)
    @balance = balance
  end

  def richer?(other) = balance > other.balance

  protected

  attr_reader :balance
end

class Visitor
  def peek(account) = account.balance
end

p Account.new(5).richer?(Account.new(3)), Account.new(3).richer?(Account.new(3))
begin
  Visitor.new.peek(Account.new(5))
rescue NoMethodError => e
  puts e.message
end
