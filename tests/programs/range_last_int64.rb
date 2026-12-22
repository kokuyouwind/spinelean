# int64 の端の Integer の Range の last(n)。途中の計算があふれない（docs/decisions/2026-12-23-cruby-mismatches.md）
def id(x) = x
lo = id(-9223372036854775808..-9223372036854775806)
p lo.last(id(1))
p lo.last(id(3))
p lo.last(id(4))
p lo.last(id(9223372036854775807))
hi = id(9223372036854775805..9223372036854775807)
p hi.last(id(0))
p hi.last(id(2))
p hi.last(id(5))
p id(9223372036854775805...9223372036854775807).last(id(9))
p id(-9223372036854775808...-9223372036854775808).last(id(2))
p id(-9223372036854775808...-9223372036854775807).last(id(2))
p id(5...-9223372036854775808).last(id(2))
p id(-9223372036854775808..9223372036854775807).last(id(2))
p id(-3..-1).last(id(9223372036854775807))
begin
  lo.last(id(-1))
rescue ArgumentError => e
  puts e.message
end
