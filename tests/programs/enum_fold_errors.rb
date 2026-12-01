# 段階19: inject のブロックの例外と、min の比較の例外
xs = [1, 2, 3]
puts xs.inject { |a, x| a + x }
puts xs.inject(0) { |a, x| a + x / (x - 2) }
