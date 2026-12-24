# ブロックなしの each_index・each_entry と、見つからないときの処理を渡す find、ブロックに渡る新しい String
# （docs/decisions/2026-12-24-out-of-model.md）
p ["a", "b"].each_index
p ["a", "b"].each_index.to_a
p ["a", "b"].each_index.size
p [5, 6].each_index.map { |i| i * 10 }
p [5, 6].each_entry.with_index.to_a
p (1..3).each_entry.map { |x| x + 1 }
p({ a: 1 }.each_entry.to_a)
e = [7, 8].each_index
p e.next
p e.next
p [1, 2].cycle(2)
p [3, 1].permutation(1)

p [1, 2, 3].find(-> { :none }) { |x| x > 5 }
p [1, 2, 3].find(-> { :none }) { |x| x > 1 }
p [1, 2, 3].find(nil) { |x| x > 5 }
p [nil, 1].find(-> { :none }) { |x| x.nil? }

"a bc".scan(/\w+/) do |w|
  w << "!"
  puts w
end
"k=v".scan(/(\w)=(\w)/) do |k, v|
  k << v
  puts k
end
"xy".each_char do |c|
  c << "."
  print c
end
puts
# `find` のブロックに、Enumerator が渡す値の組がそのまま届く
p %w[a b].each_with_index.find(-> { 9 }) { |x, i| i == 1 }
p %w[a b].each_with_index.find(-> { 9 }) { |x, i| i == 5 }
p({ a: 1, b: 2 }.each.find(-> { 9 }) { |k, v| v == 2 })
p [1, 2, 3].each_slice(2).find(-> { 9 }) { |x| x == [3] }
