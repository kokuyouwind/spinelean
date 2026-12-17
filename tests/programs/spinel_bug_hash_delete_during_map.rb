# spinel-bug: reports/2026-12-17-hash-delete-during-map.md
# 値を集める繰り返しの途中の Hash#delete（docs/decisions/2026-12-17-hash-delete-during-map.md）。CRuby 4.0.4 は、まだ渡していない組を
# 消すとその組を渡さず、集めた値にも入れない。Spinel は、変数に別の Hash を入れ直すと map が始めたときの組の数だけ回って
# [4, nil] を足し、inject・each_with_index は消した組も渡す
h = {1 => 2, 2 => 1, 3 => 4, 4 => 3}
p h.map { |k, v| h.delete(v); [k, v] }
h = {}
p h
h = {1 => 10, 2 => 20, 3 => 30, 4 => 40}
p h.inject(0) { |s, (k, v)| h.delete(4); s + v }, h
h = {1 => 10, 2 => 20, 3 => 30, 4 => 40}
p h.each_with_index.map { |(k, v), i| h.delete(3); [k, i] }, h
