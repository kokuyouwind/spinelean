# 自作の `===` を持つオブジェクトで場合分けする（docs/decisions/2026-12-24-array-pack.md）。
# 仕様は lean/SpinelSem/Specs/CaseBands.lean

class Band
  def initialize(low, high)
    @low = low
    @high = high
  end

  def ===(x) = @low <= x && x <= @high
end

def label(x, cold, hot)
  case x
  when cold then "cold"
  when hot then "hot"
  else "mild"
  end
end

cold = Band.new(-10, 5)
hot = Band.new(28, 40)
[-3, 5, 6, 27, 28, 41].each { |x| puts "#{x} #{label(x, cold, hot)}" }
p cold === 0, hot === 0
