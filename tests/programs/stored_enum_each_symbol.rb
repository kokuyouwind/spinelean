# `h.each(&:odd?)` で回す Enumerator（docs/decisions/2026-12-27-stored-enum-reads.md）
g = { a: 1, b: 2 }.collect
p g.each { |k, v| [k, v * 2] }
h = (1..3).reject
p h.each(&:odd?)
