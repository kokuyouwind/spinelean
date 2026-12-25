# to_int・to_hash を定義したクラスの値を、配列の添字と Hash#merge に渡す（docs/decisions/2026-12-25-argument-conversions.md）。
# 仕様は lean/SpinelSem/Specs/ShelfSlots.lean
class Slot
  def initialize(number)
    @number = number
  end

  def to_int = @number
end

class Sticker
  def initialize(color)
    @color = color
  end

  def to_hash = { color: @color }
end

class Pebble
end

def middle(left, center, right) = [left, center, right][Slot.new(1)]

def stickered(size, color) = { size: size, color: "none" }.merge(Sticker.new(color))

def color_of(size, color) = stickered(size, color)[:color]
def size_of(size, color) = stickered(size, color)[:size]

def refusal(item)
  [item][[Pebble.new, 1].first]
rescue TypeError => e
  e.message
end

p middle("red", "green", "blue"), color_of(3, "gold"), size_of(3, "gold")
puts refusal("red")
