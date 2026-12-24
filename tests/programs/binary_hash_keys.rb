# バイナリの文字列をキーにする Hash（docs/decisions/2026-12-24-binary-keys-symbols.md）
s = "\xC8A".b
h = {}
h[s[0]] = 1
p h.size
p h
p h["\xC8".b]
p h["\xC8"]
p h.keys[0].encoding
t = "\xFFa".b
g = { t => 1, "\xFF" => 2, "é" => 3 }
t << "z"
p g[t], g["\xFFa".b], g["é".b], g["\xFF"], g
p [["\xFF".b, 1], ["\xFF".b, 1]].uniq.size, ["\xFF".b, "\xFF", "\xFF".b].tally
