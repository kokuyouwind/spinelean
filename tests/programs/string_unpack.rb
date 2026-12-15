# String#unpack・unpack1 と Symbol#encoding（docs/decisions/2026-12-15-string-unpack.md）
s = "hello"
p s.unpack("C*")
p s.unpack("l")
p s.unpack1("l")
p s.unpack("C9")
p s.unpack("s*")
p s.unpack("a2 A* Z*")
p s.unpack("N n v V")
p s.unpack("l_ l! L> s<")
p s.unpack("x2 C X C @0 a")
p s.unpack("B* b8 H* h3")
p "aGVsbG8=".unpack("m"), "aGVs\nbG8".unpack("m"), "aGVsbG8=".unpack1("m0")
p "=41=42c=\n=4".unpack("M")
p "%:&5L;&\\\n".unpack("u")
p "hi".unpack("U*")
p "\x01\x05".unpack("w*"), "a".unpack("w")
p "abc".unpack1("sC"), "".unpack1("C")
p "a b \0 ".unpack("A*"), "ab\0cd".unpack("Z*Z*"), "ab\0cd".unpack("Z3a*")
p "abc".unpack("C#comment\nC # more\nC")
n = 0
r = "hey".unpack("C*") { |v| n += v }
p r, n
def t
  p yield
rescue ArgumentError => e
  puts "ArgumentError: " + e.message
rescue RangeError => e
  puts "RangeError: " + e.message
end
t { "hello".unpack("lo") }
t { "hello".unpack("%") }
t { "abc".unpack("x4") }
t { "abc".unpack("@4") }
t { "abc".unpack("X") }
x = +"hi"
x << "!"
p x.unpack("a*"), x.unpack1("C")
p :hello.encoding, "ab".to_sym.encoding
e = :a.encoding
p e.name, e.to_s, e.inspect, e == :b.encoding, e.ascii_compatible?, e.dummy?
p [e, 1]
