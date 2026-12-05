class Account
  attr_reader :balance

  def initialize(owner, balance)
    @owner = owner
    @balance = balance
  end

  def deposit(amount)
    @balance += amount
    self
  end

  def withdraw(amount)
    if amount > @balance
      puts "insufficient funds"
      return false
    end
    @balance -= amount
    true
  end

  def describe
    "#{@owner}: #{@balance}"
  end
end

a = Account.new("alice", 100)
a.deposit(50)
a.withdraw(500)
a.withdraw(30)
puts a.balance
puts a.describe
