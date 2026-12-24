# 開き直したクラス（docs/decisions/2026-12-24-method-table.md）。開き直した後の呼び出しだけが、新しい定義に行く。

class Account
  def initialize(n) = @n = n
  def show = "account #{@n}"
end

class Saving < Account
  def show = "saving " + super
end

a = Account.new(1)
s = Saving.new(2)
puts a.show, s.show

class Account
  def show = "[#{@n}]"
  def double = Account.new(@n * 2)
end

puts a.show, s.show, a.double.show, s.double.show

module Named
  def label = "label of #{show}"
end

p s.respond_to?(:label)

class Account
  include Named
  attr_reader :n
  def self.zero = new(0)
end

p s.respond_to?(:label)
puts s.label, Account.zero.show
p s.n
