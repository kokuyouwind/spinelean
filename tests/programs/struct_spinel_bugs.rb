# Struct で CRuby と Spinel が違う形（意味論は CRuby に合わせる。docs/decisions/2026-12-13-struct-enumerable.md）
P = Struct.new(:x)
p P.new(4).eql?(P.new(4.0))
p P.new(4).eql?(P.new(4))
