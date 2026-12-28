# トップレベルの def と同じ名前のメソッドを、持たない値に呼んだときの例外の文（docs/decisions/2026-12-28-object-methods.md）。
# トップレベルの def は Object の private のメソッドになる
def upcase(n) = n

def message
  yield
rescue NoMethodError => e
  e.message
end

puts message { nil.upcase }
puts message { [1].upcase }
puts message { :a.downcase; { a: 1 }.upcase }
puts message { nil.downcase }
p upcase(3)
