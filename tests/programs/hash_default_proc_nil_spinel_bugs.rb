# Hash#default_proc = nil で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# CRuby は既定のブロックも既定値も消す。Spinel は NoMethodError
h = Hash.new(5)
h.default_proc = nil
p h[:a]
p h.default
