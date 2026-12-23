# known-diff: CRuby の数・nil・Symbol の to_s は US-ASCII、Spinel は US-ASCII を持たず UTF-8（Spinel の docs/limitations.md）
# String#encoding（docs/decisions/2026-12-23-string-encoding.md）: 意味論は CRuby モードで US-ASCII、Spinel モードで UTF-8 と答える
n = 12
t = n.to_s
p t.encoding, 1.5.to_s.encoding, nil.to_s.encoding, :ab.to_s.encoding
p t.reverse.encoding, t[0].encoding, (t + "a").encoding, "#{n}#{n}".encoding
p t.encoding == Encoding::US_ASCII
def kind(x) = x.to_s.encoding.name
puts kind(3), kind(nil), kind("a"), kind(:"é")
