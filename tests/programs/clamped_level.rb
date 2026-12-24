# 範囲に収めてから作る new（docs/decisions/2026-12-24-own-new.md）。仕様は lean/SpinelSem/Specs/ClampedLevel.lean

class Level
  attr_reader :value

  def initialize(value)
    @value = value
  end

  def self.new(value)
    if value < 0
      super(0)
    elsif value > 100
      super(100)
    else
      super(value)
    end
  end
end

p Level.new(40).value, Level.new(-3).value, Level.new(250).value
p Level.new(Level.new(250).value).value
