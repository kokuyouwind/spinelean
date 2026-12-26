# 計器の値を、桁をそろえた指数の形で表示する（docs/decisions/2026-12-25-format-directives.md）

class Meter
  attr_reader :raw
  def initialize(raw) = @raw = raw

  # 0〜4095 に収めた読み取り値
  def reading
    if raw < 0
      0
    elsif raw > 4095
      4095
    else
      raw
    end
  end
end

def line(raw)
  "%#06x" % Meter.new(raw).reading
end

puts line(300)
puts line(-7)
puts line(9000)
