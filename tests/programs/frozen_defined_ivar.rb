# 凍結したオブジェクトのメソッドの中の `defined?(@a)`（docs/decisions/2026-12-24-rational-operands.md）
class Gauge
  def initialize
    @level = 1
  end

  def level=(v)
    @level = v
  end

  def known = defined?(@level)
  def unknown = defined?(@limit)
  def cached = @cached ||= @level * 2
end

g = Gauge.new
g.level = 3
g.freeze
p g.known, g.unknown
begin
  g.cached
rescue FrozenError => e
  puts e.class
end
