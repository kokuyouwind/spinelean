# 段階16: proc の return は、proc を作ったメソッドがまだ動いていれば、そのメソッドから戻る（CRuby と Spinel で同じ）
# docs/decisions/2026-12-01-proc-return-home.md

# 作ったメソッドの中で呼ぶ（each のブロックから）
def sum_until_big(xs)
  p = proc { |x| return x * 10 if x > 2; x }
  s = 0
  xs.each { |i| s = s + p.call(i) }
  s
end
puts sum_until_big([1, 2, 3, 4])
puts sum_until_big([1, 2])

# 別のメソッドに渡して、そこで呼ぶ（return は run を通り抜ける）
def run(f)
  f.call
  puts "run-after"
  0
end
def via_other
  p = proc { return 42 }
  run(p)
  puts "not reached"
  0
end
puts via_other

# 再帰: 作った回の呼び出しから戻る（深いところで呼んでも、外側の回の proc ならその回から）
def rec(n, q)
  p = proc { return n }
  if n > 0
    rec(n - 1, p) + 100
  else
    q.call
    7
  end
end
puts rec(2, proc { 0 })

# yield で呼ばれるブロックの中で作った proc
def each2
  yield 1
  yield 2
  0
end
def in_yield_block
  r = 0
  each2 { |i| p = proc { return i * 100 if i == 2; i }; r = r + p.call }
  r
end
puts in_yield_block

# 配列に入れてから呼ぶ・lambda を呼ぶ proc
def from_array
  l = lambda { |x| x + 1 }
  ps = [proc { 5 }, proc { return l.call(10) }]
  ps[0].call + ps[1].call
end
puts from_array

# メソッドの値は、return した proc を作った回のもの（while の中で何度も作る）
def first_over(n, t)
  i = 0
  while i < n
    p = proc { return i if i * i > t }
    p.call
    i += 1
  end
  -1
end
puts first_over(10, 30)
puts first_over(3, 30)
