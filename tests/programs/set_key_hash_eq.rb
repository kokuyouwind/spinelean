# Set をキーにした Hash どうしの ==・eql?・<=・merge（docs/decisions/2026-12-20-array-keys.md）。Set の hash と eql? は要素で
# 決まるので、同じ要素の別の Set のキーは同じキーとして比べる（前の意味論は同一性で比べ、== が false になっていた）。
h1 = {}
h1[Set[1]] = 1
h2 = {}
h2[Set[1]] = 1
p(h1 == h2)
p(h1.eql?(h2))
p(h1.merge(h2))
h2[Set[2]] = 3
p(h1 <= h2)
p(h1 == h2)
p(h1.merge(h2))
h1.update(h2)
p(h1.size)
