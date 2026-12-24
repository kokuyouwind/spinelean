# private・protected・public・private_class_method（docs/decisions/2026-12-24-visibility.md）。断られる呼び出しは NoMethodError

class Account
  def initialize(b) = @balance = b
  def >(o) = balance > o.balance
  def peek(x) = x.balance
  private def secret(n) = n
  def open(n) = secret(n) + self.secret(1)
  protected
  attr_reader :balance
end
class Sub < Account
  public
  def hi = 1
  private
  def lo = 2
end
class Other
  def peek(x) = x.balance
  def self.make = new
  private_class_method :new
end
a, b = Account.new(3), Sub.new(5)
p a > b, b > a, a.open(4), Other.make.class
def try = yield
  .then { |x| p x }
[-> { a.balance }, -> { b.lo }, -> { Other.make.peek(b) }, -> { b.peek(a) }, -> { Other.new }, -> { a.secret(p(3)) }].each do |f|
  p f.call
rescue NoMethodError => e
  puts e.message
end
p a.respond_to?(:balance), a.respond_to?(:open), [a, 1, Sub].map { _1.respond_to?(:lo) }

# protected の書き込みと、下のクラスで公開したメソッド
class Slot
  def fill(o) = (o.v ||= 7)

  protected

  attr_accessor :v
end

class OpenSlot < Slot
  def v = [:open, super]
  public :v
end

x, y = Slot.new, OpenSlot.new
p x.fill(y), y.v, x.respond_to?(:v), y.respond_to?(:v)
begin
  x.v += 1
rescue NoMethodError => e
  puts e.message
end
