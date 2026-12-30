# 後で動く def の中の `def Base.new`（docs/decisions/2026-12-30-class-body-stops.md）

class Base
  attr_reader :v

  def initialize(v = 0) = @v = v
end

class Kid < Base
end

def show(x) = x.is_a?(Base) ? [x.class, x.v] : x

def go
  def Base.new(*a) = [:late, a.size]
end

p show(Base.new), show(Kid.new(1))
go
p show(Base.new(5)), show(Kid.new(6)), show(Kid.new)
