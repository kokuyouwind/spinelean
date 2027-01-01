# `def inspect = super`・`def to_s = super`（docs/decisions/2027-01-01-object-show-order-keys.md）
class P
  def initialize(n, m = nil)
    @n = n
    @m = m
  end
  def inspect = super
  def to_s = super
end
class Q < P
  def inspect = "Q(" + super + ")"
  def to_s = "q" + super
end
def norm(s) = s.gsub(/0x\h+/, "X")
p norm(P.new(1).inspect), norm(P.new("a", [1, { b: :c }]).inspect), norm(P.new(1).to_s)
p norm(Q.new(nil).inspect), norm("<#{Q.new(2)}>"), norm([Q.new(3)].inspect)
s = P.new(+"z").inspect
s << "!"
p norm(s)
p P.new(1).inspect[0, 4], P.new(1).inspect.start_with?("#<P:0x")
