# join・inspect・chr の結果の encoding（docs/decisions/2026-12-24-byte-literals.md）。

p "a, b".split(",").map { |x| x.strip }.join("-").encoding
p ["a", 1].join.encoding
p ["é", "b"].map { |x| x.upcase }.join(" ").encoding
p "b,a".split(",").sort.join.encoding
p "a".inspect.encoding
p 65.chr("UTF-8").encoding
p 0x3042.chr(Encoding::UTF_8).encoding
p 200.chr.encoding
