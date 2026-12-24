# オブジェクト・変数に入れた配列・Hash を渡す format と `%`（docs/decisions/2026-12-24-value-ops.md）
class Path
  def initialize(s) = @s = s
  def to_s = @s
  def inspect = "#<Path #{@s}>"
end
x = Path.new("lib")
puts "open %s" % x, "[%-6s] %d" % [x, 3]
puts format("%s|%8s|%p", x, x, x)
pair = ["a", 2.5]
puts "%s=%.2f" % pair
h = { n: 7, name: x }
puts "%<n>03d %{name}" % h
puts "%c%c%3c|" % [65, "xyz", "b"]
begin
  "%{none}" % h
rescue KeyError => e
  puts e.message
end
begin
  "%s %s" % [x]
rescue ArgumentError => e
  puts e.message
end
