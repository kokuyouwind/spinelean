# proc の return・break が途中のメソッドを抜けるとき、そのメソッドの ensure は自分の変数で動く
# （docs/decisions/2026-12-07-unwind-restore.md）
def call_it(pr, x)
  begin
    x = x + 1
    pr.call
    0
  ensure
    puts x
  end
end

def home(x)
  pr = proc { return x }
  call_it(pr, 50)
  0
end
p home(3)

def home2(x)
  pr = lambda { return x }
  call_it(pr, 60)
end
p home2(4)

def pass_block(x, &b)
  begin
    x = x + 2
    call_it(b, x * 100)
  ensure
    puts x
  end
end
p(pass_block(7) { break 11 })
