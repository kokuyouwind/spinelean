# known-diff: uint-codepoint-message（4294967294 と 4294967295 の例外の文が違う。CRuby は invalid codepoint、Spinel は out of char range）
# 文字の番号とバイトを String に足す（docs/decisions/2027-01-01-string-sharing.md）
def add(s, n)
  s << n
rescue RangeError => e
  puts e.message
end

s = +"é"
[233, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, 2**31, 2**32 - 2, 2**32 - 1, 2**32, -1, -2**31].each { |n| add(s, n) }
p s, s.size, s.encoding

b = String.new
b << 233
b << "a"
p b.encoding, b.bytes
c = String.new
c << "é"
p c.encoding, c.bytes
d = String.new
d.append_as_bytes("é", 1)
p d.encoding, d.bytes
