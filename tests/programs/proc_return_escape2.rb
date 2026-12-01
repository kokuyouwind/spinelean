# 段階16: 作ったメソッドが終わった後で、同じメソッドの新しい呼び出しの中で呼んでも LocalJumpError（CRuby と Spinel で同じ）
def keep(q, first)
  p = proc { return 9 }
  if first
    p
  else
    q.call
    8
  end
end

f = keep(nil, true)
puts "a"
puts keep(f, false)
puts "never"
