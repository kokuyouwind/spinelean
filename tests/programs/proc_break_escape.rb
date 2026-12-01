# 段階14: 作った呼び出しが終わった後の、`&blk` に渡したブロックの break は LocalJumpError（CRuby と Spinel で同じ）
def mk(&b)
  b
end
q = mk { |x| break x }
puts "before"
puts q.call(3)
puts "after"
