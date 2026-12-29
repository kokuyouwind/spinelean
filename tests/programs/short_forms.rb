# 短い書き方（docs/decisions/2026-12-29-short-forms.md）
# shareable_constant_value: literal
SIZES = { small: [1, 2], names: ["s", "m"] }
# shareable_constant_value: none
p SIZES.frozen?, SIZES

def box(width:, height: 1) = { width:, height: }
width = 3
p box(width:), { width:, "k" => { width: } }

def at(i) = (print(i, " "); i)
s = +"hello"
s[at(0), at(2)] += "-"
p s
s[1, 1] &&= "E"
p s

for $row, seat in [[1, :a], [2, :b]]
  p [$row, seat]
end
p $row
BEGIN { puts "before" }
END { puts "after" }

n = 0
[1, 2].each do |x|
  n += 1
  redo if n < 3
  raise "stop" if x == 2
  p [x, n]
rescue => e
  p e.message
end

case 5
in ->(z) { z > 2 } then p :big
end
case [1, 2, 3]
in [first, *] then p first
end
