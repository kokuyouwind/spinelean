# 段階12: return の形（docs/decisions/2026-12-01-return.md）。CRuby・Spinel・意味論の一致を見る
# 値なし・値あり、if / unless の修飾子、while・until・each・map・times の中、case の中、lambda の中、
# ブロックを受け取るメソッド自身の本体、インスタンスメソッド、return の値を使う式
def f(x)
  return if x < 0
  return x * 2 if x > 10
  x
end
puts f(-1)
puts f(11)
puts f(3)

def g(a)
  a.each { |x| return x if x > 2 }
  0
end
puts g([1, 5, 3])
puts g([1])

def m(a)
  a.map { |x| return -1 if x < 0; x * 10 }
end
puts m([1, 2])[1]
puts m([1, -2, 3])

def t(n)
  n.times { |i| return i if i * i > 10 }
  -1
end
puts t(10)
puts t(2)

def u(n)
  i = 0
  until i > n
    return i if i % 7 == 6
    i += 1
  end
  nil
end
puts u(100)
puts u(3)

def c(x)
  case x
  when 1 then return "one"
  when 2..5 then return "few"
  end
  "many"
end
puts c(1)
puts c(3)
puts c(9)

def nested(n)
  (1..n).each do |i|
    (1..n).each do |j|
      return i * 100 + j if i * j == 12
    end
  end
  0
end
puts nested(6)
puts nested(2)

def lam(x)
  l = lambda { |y| return y + 1 if y > 0; 0 }
  l.call(x) * 10
end
puts lam(4)
puts lam(-4)

def each2
  yield 1
  return 99 if block_given?
  yield 2
end
puts each2 { |v| v }

class Box
  def initialize(v)
    @v = v
  end

  def get_or(d)
    return d if @v == nil
    @v
  end
end
puts Box.new(nil).get_or(5)
puts Box.new(3).get_or(5)

def tail(x)
  return f(x) + 1
end
puts tail(20)

def side(x)
  puts "before"
  return x
  puts "after"
end
puts side(1)
