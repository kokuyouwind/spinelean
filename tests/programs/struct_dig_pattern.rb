# Struct の dig・===（パターン引数の all?・any?・grep など）・ブロックなしの Enumerator・cycle・lazy
# （docs/decisions/2026-12-16-struct-regexp-string-rest.md）
S = Struct.new(:a, :b)
T = Struct.new(:x, :y, :z)

x = S.new([10, 20], { k: 1 })
p x.dig(:a)
p x.dig(:z)
p x.dig(5)
p x.dig(-1)
p x.dig(-3)
p x.dig("b")
p x.dig(:a, 1)
p x.dig(:b, :k)
p x.dig(:a, 5, 3)
p S.new(S.new(1, 2), 3).dig(:a, :b)
p S.new(S.new([1, [2, 3]], 0), 9).dig(0, :a, 1, 0)

u = S.new(1, 2)
p u === S.new(1, 2)
p u === S.new(1, 3)
p u === 3
xs = [S.new(1, 2), S.new(1, 3)]
p xs.any?(S.new(1, 3))
p xs.all?(S.new(1, 3))
p xs.none?(S.new(2, 2))
p xs.one?(S.new(1, 2))
p xs.grep(S.new(1, 3))
p xs.grep_v(S.new(1, 3))

t = T.new(1, 2, 3)
p t.all?(1)
p t.any?(2)
p t.grep(2)
p t.each_slice(2).to_a
p t.each_cons(2).to_a
p t.each_cons(4).to_a
p t.each_slice(5).to_a
p t.map.with_index { |v, i| v * i }
p t.each_with_object([]).to_a
p t.cycle(2).to_a
p t.cycle(2) { |v| print v }
puts
p t.lazy.map { |v| v * 10 }.to_a
p t.lazy.select { |v| v.odd? }.first(1)
p t.each_slice(2) { |s| p s }
p t.each_cons(2) { |s| p s }
begin
  t.each_slice(0)
rescue ArgumentError => e
  p e.message
end
