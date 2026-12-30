# values_at に渡す、使われないブロック（docs/decisions/2026-12-30-block-and-file-stops.md）

h = Hash.new { |_, k| k.to_s * 2 }
h[1] = "one"
p h.values_at(1, :a, &nil)
p h.values_at((puts "key"; 1), &(puts "block"; proc { 9 }))
