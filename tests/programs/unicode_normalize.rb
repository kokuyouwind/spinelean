# String#unicode_normalize・unicode_normalize!・unicode_normalized?（docs/decisions/2026-12-22-unicode-normalize.md）
def show(s)
  puts s.codepoints.map { |c| c.to_s(16) }.join(" ")
end

# 合成文字、結合文字の並べ替え、互換文字、ハングル
["\u00e9", "e\u0301", "a\u0323\u0301", "a\u0301\u0323", "\ufb01", "\u1e9b\u0323", "\uac01", "\u1100\u1161\u11a8",
 "\u2460\uff76\uff9e", "\u212b", "\u0344", "\u0301a", "caf\u00e9 abc"].each do |s|
  show(s.unicode_normalize)
  show(s.unicode_normalize(:nfd))
  show(s.unicode_normalize(:nfkc))
  show(s.unicode_normalize(:nfkd))
  p [s.unicode_normalized?, s.unicode_normalized?(:nfd), s.unicode_normalized?(:nfkc), s.unicode_normalized?(:nfkd)]
end

# 見た目が同じ2つの文字列は、正規化すると等しい
a = "caf\u00e9"
b = "cafe\u0301"
p a == b
p a.unicode_normalize(:nfd) == b.unicode_normalize(:nfd)
p a.unicode_normalize == b.unicode_normalize

# ASCII だけの文字列は変わらない
p "hello".unicode_normalize(:nfkd)
p "hello".unicode_normalized?(:nfc)

begin
  "\u00e9".unicode_normalize(:nfx)
rescue ArgumentError => e
  puts e.message
end
begin
  "\u00e9".unicode_normalized?("nfc")
rescue ArgumentError => e
  puts e.message
end
