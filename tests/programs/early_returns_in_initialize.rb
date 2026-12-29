# 途中で終わる initialize（docs/decisions/2026-12-29-short-forms.md）
class Seat
  attr_reader :row, :note

  def initialize(row, tags = [])
    @row = row
    return if row.zero?
    tags.each { |t| return @note = "first #{t}" if t.size > 2 }
    @note = "none"
  end
end

class Booked < Seat
  attr_reader :by

  def initialize(row, by)
    super(row)
    return (@by = :nobody) unless by
    raise ArgumentError, "blank" if by.empty?
    @by = by
  rescue ArgumentError => e
    @by = e.message
    return if row == 1
    @by += "!"
  end
end

p Seat.new(0).note, Seat.new(2, %w[ab window]).note, Seat.new(3, %w[ab]).note
p [nil, "Ann", ""].map { |by| Booked.new(1, by).by }
p Booked.new(2, "").by, Booked.new(0, "Bo").note
