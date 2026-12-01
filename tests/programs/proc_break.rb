# 段階14: `&blk` を受け取るメソッドに書いたブロックの break と return（docs/decisions/2026-12-01-block-return.md）
# break はブロックを書いた呼び出しを値つきで終え、return は呼び出しを書いたメソッドから戻る
def m(&b)
  r = b.call(1)
  r + 100
end

def w(x)
  v = m { |y| break x * 2 if x > 0; y }
  v + 1
end
puts w(5)
puts w(-1)

def m2(&b)
  m(&b) + 7
end
puts(m2 { |y| break 42 })
puts(m2 { |y| y })

def ret_from(x)
  m { |y| return x * 2 if x > 0; y }
  -5
end
puts ret_from(5)
puts ret_from(-1)

class Box
  def initialize(n)
    @n = n
  end

  def run(&b)
    b.call(@n) * 2
  end

  def each_item
    yield(@n)
    yield(@n + 1)
    0
  end
end

def f(x)
  v = Box.new(x).run { |y| break y + 100 if y > 3; y }
  v + 1
end
puts f(5)
puts f(1)

def g(x)
  Box.new(x).run { |y| return y * 7 if y > 3; y }
  -1
end
puts g(5)
puts g(1)

def rec(n, &b)
  if n == 0
    b.call(0)
  else
    rec(n - 1) { |z| break 50 + n } + 1000
  end
end
puts(rec(2) { |z| z })

def nested_yield(x)
  Box.new(x).run { |y| Box.new(y).each_item { |w| return w if w > 5 }; 3 }
  0
end
puts nested_yield(5)
puts nested_yield(1)
