# 段階13: NaN・無限大の floor(0) は FloatDomainError（引数なしの floor と同じ）
puts 1.5.ceil(0)
puts (0.0 / 0.0).floor(0)
