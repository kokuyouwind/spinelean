# 段階7: トップレベルのメソッドと block_given?（docs/decisions/2026-11-30-block-control.md）
def twice(x)
  if block_given?
    yield(yield(x))
  else
    x * 2
  end
end

puts twice(3)
puts twice(3) { |v| v + 1 }
puts block_given?

def count_while(n)
  c = 0
  i = 0
  while i < n
    i = i + 1
    next if i % 3 == 0
    c = c + 1
    break if c >= 5
  end
  c
end

puts count_while(4)
puts count_while(100)
s = 0
3.times do |k|
  next if k == 1
  s = s + twice(k) { |v| v + 10 }
end
puts s
