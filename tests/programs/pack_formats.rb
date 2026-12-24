# Array#pack と、数の書式の String#unpack（docs/decisions/2026-12-24-array-pack.md）

p [1, 2, 255].pack("C*"), [65, 66].pack("U*"), [1].pack("n") + [1].pack("v")
p [1, -2].pack("l>l<"), [2**40].pack("q>").bytes, [-1].pack("S")
p ["abc", "de"].pack("A5a3"), ["abc"].pack("Z*"), ["616263"].pack("H*"), ["1010"].pack("B8")
p ["hello world"].pack("m"), ["hello world"].pack("m0"), ["a=b\n"].pack("M"), ["abc"].pack("u")
p [300].pack("w").bytes, [1.5, -0.25].pack("Eg").bytes
p [1, 2].pack("Cx2C"), [1, 2, 3].pack("C3X"), [1].pack("C@4")

p "\x01\x02\xff\xff".unpack("CCs"), "\x00\x00\x01\x00".unpack1("N"), [1, 2, 3].pack("s*").unpack("s*")
p [1.5, 2.25].pack("d2").unpack("d*"), [300, 5].pack("w*").unpack("w*")

def try
  yield
rescue StandardError => e
  puts "#{e.class}: #{e.message}"
end

try { [1].pack("CC") }
try { ["a"].pack("C") }
try { [1].pack("a") }
try { [nil].pack("N") }
