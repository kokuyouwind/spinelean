# 自作のクラスと Struct・Data のオブジェクトが、はじめから持っているメソッド（docs/decisions/2026-12-28-object-methods.md。
# 定理の対象。lean/SpinelSem/Specs/SeatRecords.lean）
Seat = Struct.new(:row, :number)
Ticket = Data.define(:seat, :price)

class Shelf
  include Enumerable

  def initialize(low, high)
    @low = low
    @high = high
  end

  def each
    yield @low
    yield @high
    self
  end
end

def same_ticket?(price, other) = Ticket.new(seat: 1, price: price).eql?(Ticket.new(seat: 1, price: other))

def ends(row, number) = Seat.new(row, number).values_at(0, -1)

p same_ticket?(300, 300), same_ticket?(300, 300.0)
p ends(4, 12)
p Shelf.new(3, 40).grep(1..10), Shelf.new(3, 40).grep_v(1..10)
p Seat.new(1, 2) === Seat.new(1, 2), Seat.new(1, 2) <=> Seat.new(1, 3)
