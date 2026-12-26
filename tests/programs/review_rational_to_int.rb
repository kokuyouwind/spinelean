# to_int は1度だけ呼ぶ（docs/decisions/2026-12-25-numeric-conversions.md）
class Ticket
  def initialize = @n = 0
  def to_int = @n += 1
end
t = Ticket.new
p Rational(t)
p Rational(t)
