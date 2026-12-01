# 段階16: 作ったメソッドが終わった後で呼んだ proc の return は LocalJumpError（CRuby と Spinel で同じ）
# 同じメソッドの別の呼び出しの中で呼んでも、作った回の呼び出しではないので LocalJumpError
def mk(n)
  proc { return n }
end

def again(q, k)
  if k == 0
    q.call
  else
    again(q, k - 1)
  end
  5
end

def mk_and_call(q)
  p = proc { return 1 }
  q.call
  p
end

puts "x"
q = mk(3)
mk_and_call(proc { 0 })
puts again(q, 2)
puts "never"
