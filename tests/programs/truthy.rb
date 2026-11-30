# 真偽値・nil・比較・ローカル変数・elsif / unless。
def classify(n)
  if n < 0
    -1
  elsif n == 0
    0
  else
    1
  end
end

def pick(c)
  if c
    1
  else
    2
  end
end

puts(1 < 2)
puts(1 == 2)
puts(3 != 3)
puts nil
puts pick(nil)
puts pick(false)
puts pick(0)
puts(if false then 1 end)
x = classify(-5)
y = x * 10
puts y
puts classify(0)
unless x == 1
  puts 7
end
