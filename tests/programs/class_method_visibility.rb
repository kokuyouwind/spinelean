# クラスの関数の可視性（docs/decisions/2026-12-29-definition-rest.md）
class Bank
  def self.rate = 3
  def self.fee = 1
  def self.total = rate + fee
  class << self
    protected :rate
    private
    def secret = 7
  end
  send(:private_class_method, :fee)
  def self.ask(other) = other.rate
end

class Branch < Bank
end

def try
  p yield
rescue NoMethodError => e
  puts e.message
end
try { Bank.rate }
try { Bank.fee }
try { Bank.secret }
try { Branch.total }
try { Bank.ask(Branch) }
try { Bank.send(:fee) }
