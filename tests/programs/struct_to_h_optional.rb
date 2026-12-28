# spinel-bug: reports/2026-12-28-struct-to-h-optional.md
# Struct の to_h は、名前と値の2つをブロックに渡す
Point = Struct.new(:x, :y)
p Point.new(3, 4).to_h { |k, v = 9| [k, v] }
p Point.new(3, 4).to_h { |k, *r| [k, r] }
