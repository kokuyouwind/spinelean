# メソッドを持つ例外クラスを、中身のないクラスが継ぎ、そのまた子を投げて、いちばん上の名前で受け取る
class BookingError < StandardError
  def code = 409
end

class SeatError < BookingError
end

class FullError < SeatError
end

def reserve(seats, wanted)
  raise FullError, "full" if wanted > seats

  seats - wanted
end

def status(seats, wanted)
  reserve(seats, wanted)
rescue BookingError => e
  e.code
end

p status(5, 2), status(5, 6)
begin
  reserve(1, 2)
rescue SeatError => e
  p e.class, e.message, e.code
end
