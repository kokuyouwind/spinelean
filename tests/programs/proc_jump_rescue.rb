# lean-out-of-model: spinel
# proc の return・break と LocalJumpError を受け取る rescue（docs/decisions/2026-12-25-block-passing.md）
def home = $e = proc { return (puts "v"; 99) }
def live
  x = proc { |v| return v }
  begin
    x.call(3)
  rescue => e
    p :no
  ensure
    puts "ens"
  end
  4
end
home
p live
p(($e.call rescue 7))
def rec(n, pr = nil)
  q = pr || proc { return [:r, n] }
  return rec(n - 1, q) if n > 0
  begin
    q.call
  rescue LocalJumpError => e
    :bad
  end
end
p rec(0), rec(3)
def m
  l = -> { [1, 2].each { |x| return x }; 3 }
  k = lambda { |y| proc { return y }.call; 9 }
  p l.call, k.call(5)
  z = lambda { proc { return 1 } }.call
  begin; z.call; rescue LocalJumpError => e; p e.message; end
  :done
end
p m
def keep(&b) = (@k = b; :kept)
p(keep { break 5 })
begin; @k.call; rescue LocalJumpError => e; p e.message; end
def now(&b) = b.call(1)
p(now { |x| break x + 1 })
