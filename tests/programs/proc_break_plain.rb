# 段階14: proc { } の break は LocalJumpError（CRuby と Spinel で同じ）
def apply(&b)
  b.call(2)
end
p = proc { |x| break x }
puts "start"
puts apply(&p)
puts "never"
