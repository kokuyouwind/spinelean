# 段階9: Ruby 4.0 では Float を 0.0 / -0.0 / 0 で割った余りは ZeroDivisionError（NaN ではない）
puts 1.5 % 1.0
puts 5.0 % -0.0
