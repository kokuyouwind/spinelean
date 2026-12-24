# 受け手が持たないメソッドを呼んだときの例外から、受け手と引数を取り出す（docs/decisions/2026-12-25-error-fields.md）。
# 仕様は lean/SpinelSem/Specs/RingBell.lean
class Bell
  def initialize(sound)
    @sound = sound
  end

  def ring(times) = @sound
end

class Stone
  attr_reader :weight

  def initialize(weight)
    @weight = weight
  end
end

def ring_or(thing, times, other)
  thing.ring(times)
rescue NoMethodError
  other
end

def refused_args(thing, times)
  thing.ring(times)
rescue NoMethodError => e
  e.args
end

def refused_weight(thing, times)
  thing.ring(times)
rescue NoMethodError => e
  e.receiver.weight
end

def bell_or(sound, other) = ring_or(Bell.new(sound), 1, other)
def stone_or(times, other) = ring_or(Stone.new(3), times, other)
def stone_arg(times) = refused_args(Stone.new(3), times)[0]
def stone_weight(weight, times) = refused_weight(Stone.new(weight), times)

p bell_or("ding", "silence"), stone_or(4, "silence"), stone_arg(4), stone_weight(7, 4)
