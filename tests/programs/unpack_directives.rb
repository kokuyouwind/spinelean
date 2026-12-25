# 意味論の `unpack` が持たなかった書式と値（docs/decisions/2026-12-25-unpack-directives.md）

bytes = [1.5, -0.25, 1e40].pack("Eeg") + "\xFF\x80".b
p bytes.unpack("Ee")
p bytes.unpack1("g", offset: 12), bytes.unpack("C*", offset: 16)

# ASCII でないバイトを取り出す
p "\xE3\x81\x82xyz ".b.unpack("a3A*"), "ab\0cd\0".unpack("Z*Z*")
p ["\x00\xFFabc".b].pack("m").unpack("m"), ["é=\n"].pack("M").unpack1("M"), ["\x80hello".b].pack("u").unpack1("u")
p "あé".unpack("U*"), [300, 2**70].pack("w*").unpack("w*")

# int64 に収まらない整数
p ("\xFF".b * 16).unpack("Q>q<"), [2**63].pack("Q").unpack1("Q")

# 書式を変数で渡す形、位置を動かす書式
layout = "x2 a2 X2 n @0 C"
p "\x01\x02\x03\x04".b.unpack(layout)

def try
  yield
rescue ArgumentError, RangeError => e
  puts "#{e.class}: #{e.message}"
end
try { "ab".unpack("x3") }
try { "ab".unpack("a", offset: 3) }
try { "!!".unpack("m0") }
try { "ab".unpack("a!") }
[9223372036854775808, -9223372036854775809, 9223372036854775807, -9223372036854775808].each do |i|
  "abcde".unpack("a", offset: i)
rescue RangeError, ArgumentError => e
  puts "#{e.class}: #{e.message}"
end
