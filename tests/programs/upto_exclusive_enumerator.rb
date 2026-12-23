# 端を含むかを渡した String#upto の Enumerator（docs/decisions/2026-12-22-sort-enumerator-rest.md）
e = "a".upto("e", true)
p e.to_a
p e.map { |x| x + "!" }
e.with_index { |x, i| puts "#{i}#{x}" }
p e.next
p e.next
p e.first(2)
p "a".upto("e", false).to_a
p "08".upto("11", true).to_a
