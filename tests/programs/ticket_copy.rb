# 写したオブジェクトを書き換えても、もとのオブジェクトは変わらない（docs/decisions/2026-12-24-object-copies.md）。
# 仕様は lean/SpinelSem/Specs/TicketCopy.lean
class Ticket
  attr_accessor :seat
  attr_reader :copies

  def initialize(seat)
    @seat = seat
    @copies = 0
  end

  def initialize_copy(other) = @copies = other.copies + 1
end

def moved(ticket, seat)
  copy = ticket.dup
  copy.seat = seat
  copy
end

def new_seat(from, to) = moved(Ticket.new(from), to).seat

def old_seat(from, to)
  ticket = Ticket.new(from)
  moved(ticket, to)
  ticket.seat
end

def copies_of(seat, to) = moved(Ticket.new(seat), to).copies

p new_seat(12, 30), old_seat(12, 30), copies_of(12, 30)
