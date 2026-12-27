# クラスの別名を開き直す形と、クラスの関数を名前で呼ぶ形（docs/decisions/2026-12-27-core-calls.md）
class Ticket
  def self.issue(*names, count: 1) = names.map { |n| [n, count] }
  def self.open = new(0)
  def initialize(id) = @id = id
  attr_reader :id
end

class DayTicket < Ticket; end

Pass = Ticket
class Pass
  def label = "pass #{id}"
end

Number = 1.class
class Number
  def seats = "#{self} seats"
end

p Ticket.new(3).label, DayTicket.new(4).label
p Pass, Pass.equal?(Ticket), Number
p 5.seats
p Ticket.send(:issue, "a", "b", count: 2)
p DayTicket.__send__(:issue, "c")
p DayTicket.public_send(:new, 8).id
p DayTicket.send(:open).class
