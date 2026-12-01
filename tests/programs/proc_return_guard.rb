# 段階16（作ったメソッドが動いている間の proc の return）の目標プログラム。
# 定理は lean/SpinelSem/Specs/ProcReturnGuard.lean。docs/decisions/2026-12-01-proc-return-home.md

# 負の値を見つけたら、check の中の return で checked_sum から -1 を返す
def checked_sum(a, b)
  check = proc { |x| return -1 if x < 0 }
  check.call(a)
  check.call(b)
  a + b
end

# f を x で呼んでから 0 を返す（f の中の return は、ここを通り抜けて f を作ったメソッドから戻る）
def run_check(f, x)
  f.call(x)
  0
end

# 0 から n - 1 までで、x * x >= t になる最初の x。なければ -1
def first_square_at_least(n, t)
  found = proc { |x| return x if x * x >= t }
  i = 0
  while i < n
    run_check(found, i)
    i += 1
  end
  -1
end

# proc を作って返すだけ。返した proc の return は、呼んだときには make_guard が終わっているので LocalJumpError
def make_guard
  proc { return 1 }
end

puts checked_sum(3, 4)
puts checked_sum(-3, 4)
puts checked_sum(3, -4)
puts first_square_at_least(10, 20)
puts first_square_at_least(3, 20)
g = make_guard
puts "before"
g.call
puts "never"
