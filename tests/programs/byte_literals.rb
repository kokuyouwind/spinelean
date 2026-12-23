# 正しくない UTF-8 の文字列リテラルと、バイト列の String のメソッド（docs/decisions/2026-12-24-byte-literals.md）。
# ランダムな差分テストは harness/byte_str_check.rb。

# UTF-8 として正しくないリテラル
s = "a\xFFb"
p s, s.valid_encoding?, s.bytes, s.length, s.encoding
p s + "c", s * 2, "#{s}!", s == "a\xFFb", s == "ab"
p s.scrub("?"), s.chars, s.reverse, s[1], s[0], s.index("b")
s.each_char { |c| p c }
begin
  s.ord + "\xFF".ord
rescue ArgumentError => e
  puts e.message
end

# ASCII-8BIT の String にバイトを足す
b = "".b
b << 0x50 << 0xFF
b << "K"
b.append_as_bytes(3, 0x104)
p b, b.encoding, b.bytesize
b.setbyte(1, 0x4B)
p b, b.ascii_only?
p b.unpack("C*"), b.unpack1("a2")
p ["a".b, "\xFF".b].join("-"), ["é", "b"].join(",".b)
begin
  "é" + "\xFF".b
rescue Encoding::CompatibilityError => e
  puts e.message
end
p "é".b == "é", "é".b.force_encoding("UTF-8") == "é"

# 整数の文字
p 200.chr, 65.chr, 0x3042.chr("UTF-8"), 200.chr.encoding
begin
  0x110000.chr("UTF-8")
rescue RangeError => e
  puts e.message
end
