# ブロックつきの Hash#fetch_values・Array#fetch_values（docs/decisions/2026-12-22-string-block-more.md）
h = { a: 1, "b" => 2 }
p h.fetch_values(:a, :c, "b", :d) { |k| k.to_s * 2 }
p h.fetch_values { |k| k }
p h.fetch_values(:z, :a) { |k| break k }
p h.fetch_values(:a) { raise "never" }
p h
xs = [10, 20, 30]
p xs.fetch_values(0, 5, -1, -4) { |i| i * 2 }
p xs.fetch_values { |i| i }
begin
  xs.fetch_values(0, 9) { |i| raise ArgumentError, "no #{i}" }
rescue ArgumentError => e
  p e.message
end
begin
  xs.fetch_values(0, 9)
rescue IndexError => e
  p e.message
end
