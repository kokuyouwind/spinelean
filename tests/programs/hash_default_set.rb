# Hash#default= と default_proc=(nil)（docs/decisions/2026-12-17-rationalize-eps.md）
h = { a: 1 }
h.default = 0
p h[:b]
p h.default
p h.fetch(:a)
p(h.default = 5)
p h[:zz]
counts = {}
counts.default = 0
%w[x y x z x].each { |w| counts[w] += 1 }
p counts
g = Hash.new(3)
g.default = nil
p g[:q]
p g.dig(:q)
words = { "a" => 1 }
words.default = 7
p words["b"]
p words.size
