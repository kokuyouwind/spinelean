# lambda は引数の数が合わないと ArgumentError（段階8。CRuby も Spinel も同じ）
l = ->(x, y) { x + y }
puts l.call(1, 2)
puts l.call([1, 2])
