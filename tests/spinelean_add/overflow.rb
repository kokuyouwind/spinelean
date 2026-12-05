# bin/spinelean add の確認用（harness/spinelean_add_check.rb）。CRuby モードと Spinel モードで出力が違う
# （Spinel モードはオーバーフローで RangeError）ので、全体の出力の定理・主張は2つ（段階26）

def big(n)
  n * 4
end

puts 1
puts big(4611686018427387904)
