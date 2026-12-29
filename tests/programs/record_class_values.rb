# Struct と Data のクラスの値の [] と members（docs/decisions/2026-12-25-class-value-calls.md）
Pair = Struct.new(:left, :right)
Spot = Data.define(:x, :y)

[Pair, Spot].each do |k|
  r = k[1, 2]
  p r, k.members
end
begin
  [Pair].each { |k| k[1, 2, 3] }
rescue ArgumentError => e
  puts e.message
end
