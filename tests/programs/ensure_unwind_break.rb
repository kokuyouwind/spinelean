# ブロックの break・return が途中のメソッドを抜けるとき、そのメソッドの ensure は自分の変数で動く
# （docs/decisions/2026-12-07-unwind-restore.md。Spinel のテスト test/inlined_setjmp_string_alias.rb で見つけた誤り）
def guard(x)
  begin
    x = x + 1
    yield
    0
  ensure
    puts x
  end
end

def outer(x)
  begin
    x = x * 10
    guard(x + 5) { yield }
    0
  ensure
    puts x
  end
end

p(outer(1) { break 7 })

def ret_outer(x)
  outer(x) { return x + 100 }
  0
end
p ret_outer(2)

def deep(y)
  y = y + 1000
  outer(y) { yield }
end
p(deep(3) { break 9 })

def each_guard(x)
  [1, 2].each do |i|
    begin
      x = x + i
      yield i
    ensure
      puts x
    end
  end
  0
end
p(outer(4) { each_guard(50) { |i| break i * 3 if i == 2 } })

y = 5
p(guard(1) { y = y + 1; break y })
p y
z = 0
p(outer(2) { z = z + 1; break z })
p z
