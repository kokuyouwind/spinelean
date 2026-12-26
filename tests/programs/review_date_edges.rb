# 後ろから数えた通算日と、`||=`・store で Hash のキーにする Date
require "date"
puts Date.ordinal(2023, -1), Date.ordinal(2024, -366)
p Date.valid_ordinal?(2023, -366)
h = { a: 0 }
h[Date.new(2026, 1, 1)] ||= 1
h[Date.new(2026, 1, 1)] ||= 2
p h.size
g = { a: 0 }
g.store(Date.new(2026, 1, 1), 1)
g.store(Date.new(2026, 1, 1), 2)
p g.size
