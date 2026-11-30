# 段階7: 入れ子のブロックからの break がどの呼び出しを終えるか（docs/decisions/2026-11-30-block-control.md）
def run_a
  yield
  puts "a-end"
  1
end

def run_b
  yield
  puts "b-end"
  2
end

# 内側のブロックの break は run_b だけを終える
r = run_a do
  x = run_b { break 10 }
  puts x
end
puts r

# 外側のブロックの break は、内側の呼び出しの中からでも run_a を終える
def relay
  run_b { yield }
end

r = run_a do
  y = relay { break 20 }
  puts y
end
puts r

# 外側のブロックの break が、内側を通り越して外側の呼び出しを終える
t = 0
r = run_a do
  run_b do
    t = 7
  end
  [1, 2, 3].each do |k|
    t = t + k
    break if k == 2
  end
  puts t
  0
end
puts r

def sum_rec(n)
  if n == 0
    0
  else
    yield(n) + sum_rec(n - 1) { |v| yield(v) }
  end
end

puts sum_rec(4) { |v| v * 2 }

def no_block
  yield
end

no_block
