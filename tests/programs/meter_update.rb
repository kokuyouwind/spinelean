# 同じ `update(step: n)` を、Hash にもこのファイルのクラスにも送る（docs/decisions/2026-12-24-own-method-keywords.md）
class Meter
  def initialize(total)
    @total = total
  end

  def update(change)
    @total = @total + change[:step]
  end
end

def advance(target, n)
  target.update(step: n)
end

m = Meter.new(10)
puts advance(m, 5)
puts advance(m, -7)
h = {step: 1, name: 2}
p advance(h, 9)
p h
