# spinel-bug: reports/2026-12-30-string-new-splat-count.md
# 自作の initialize がある String.new の引数の数（docs/decisions/2026-12-30-core-and-conversion-stops.md）

class String
  def initialize(*) = nil
end
begin
  p String.new(*[1, 2])
rescue ArgumentError => e
  puts e.message
end
