# 整数の10進表記を桁ごとに組み立てる（BalasRuby 段階2の目標プログラム）。
# 仕様: 0 以上の n に対して、結果は Integer#to_s と同じ（lean/SpinelSem/Specs/DigitsStr.lean）
def digits_str(n)
  if n < 10
    n.to_s
  else
    digits_str(n / 10) + (n % 10).to_s
  end
end

puts digits_str(0)
puts digits_str(7)
puts digits_str(1203)
puts digits_str(9223372036854775807)
puts digits_str(1203) == 1203.to_s
