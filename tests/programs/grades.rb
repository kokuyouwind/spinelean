# 段階11の目標プログラム（docs/decisions/2026-12-01-range-until.md）: Range・範囲のパターンの case・until・修飾子の if/unless/while
# 仕様の証明は lean/SpinelSem/RangeExamples.lean

# 点数（0〜100）から成績。範囲の外は "invalid"
def grade(score)
  case score
  when 90..100 then "A"
  when 80...90 then "B"
  when 70...80 then "C"
  when 0...70 then "D"
  else "invalid"
  end
end

# 点数として正しいか（Range#include?）
def valid?(score)
  (0..100).include?(score)
end

# 範囲の中の整数の和（Range#each）
def range_sum(a, b)
  s = 0
  (a..b).each { |i| s += i }
  s
end

# 0 から 100 に丸める（修飾子の if と unless）
def clamp(x)
  x = 0 if x < 0
  x = 100 unless x <= 100
  x
end

# 10 進の桁数（until）
def digits(n)
  d = 1
  until n < 10
    n /= 10
    d += 1
  end
  d
end

# n 以上の最小の 10 の倍数（修飾子の while）
def round_up10(n)
  n += 1 while n % 10 != 0
  n
end

puts grade(95)
puts grade(80)
puts grade(79)
puts grade(-1)
puts grade(101)
puts valid?(100)
puts valid?(101)
puts range_sum(1, 100)
puts range_sum(5, 4)
puts clamp(-7)
puts clamp(42)
puts clamp(250)
puts digits(0)
puts digits(2027)
puts round_up10(2027)
puts round_up10(2030)
puts round_up10(-15)
