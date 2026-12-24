# 端がオブジェクトの Range を渡す clamp（docs/decisions/2026-12-24-value-ops.md）
class Ver
  include Comparable
  attr_reader :n
  def initialize(n) = @n = n
  def <=>(other) = @n <=> other.n
end
lo = Ver.new(2)
hi = Ver.new(8)
p Ver.new(5).clamp(lo..hi).n, Ver.new(1).clamp(lo..hi).n, Ver.new(9).clamp(lo..hi).n
p Ver.new(9).clamp(..hi).n, Ver.new(1).clamp(lo..).n
begin
  Ver.new(5).clamp(lo...hi)
rescue ArgumentError => e
  puts e.message
end
