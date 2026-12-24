# `Hash.new { … }` の既定値を、`h[k]` のほかの書き方で読む。`Set.new` に渡すブロック（docs/decisions/2026-12-24-array-pack.md）

h = Hash.new { |hash, k| hash[k] = k.to_s * 2 }
p h.default, h.default_proc.nil?, h.default(:a), h
p h.values_at(:b, :c), h.dig(:d), h
p "cat".gsub(/[ac]/, Hash.new { |_, k| k.upcase }), "cat".sub(/t/, { "t" => "r" })

tree = Hash.new { |hash, k| hash[k] = Hash.new(0) }
tree[:x][:y] += 1
p tree.dig(:x, :y), tree.dig(:x, :z), tree
begin
  tree.dig(:x, :y, :z)
rescue TypeError => e
  puts e.message
end

g = Hash.new(5)
p g.default, g.default_proc, g.dig(:q), g.values_at(:q)

require "set"
s = Set.new([1, 2, 3, 4]) { |x| x % 3 }
p s, s.size, Set.new(nil) { |x| x }
