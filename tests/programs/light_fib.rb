# 段階38 の目標プログラム: Symbol（信号の色）・定数・多重代入（フィボナッチ数の組の更新と入れ替え）
STEPS = 3

def next_light(s)
  case s
  when :green then :yellow
  when :yellow then :red
  else :green
  end
end

def cycle(s, n)
  i = 0
  while i < n
    s = next_light(s)
    i += 1
  end
  s
end

def fib_pair(n)
  a, b = 0, 1
  i = 0
  while i < n
    a, b = b, a + b
    i += 1
  end
  a
end

p next_light(:green)
p cycle(:red, STEPS)
puts fib_pair(10)
x, y = fib_pair(5), fib_pair(6)
x, y = y, x
puts x - y
