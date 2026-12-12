# 始まりと終わりの符号が違う Integer の Range の bsearch で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-12-range-bsearch-mid-rounding.md
# CRuby は真ん中 (low + high) / 2 を 0 の向きに丸め（C の `/`）、Spinel は負の向きに丸める（docs/decisions/2026-12-12-range-methods.md）
p((-3..2).bsearch { |v| print v, " "; false })
p((-5..2).bsearch { |v| v < -2 ? 1 : 0 })
