# 段階20: each_with_index のブロックの例外（ZeroDivisionError）は外に出る
[3, 0, 1].each_with_index { |x, i| puts 6 / (x - i * 3) }
