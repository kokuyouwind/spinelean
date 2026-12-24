# バイナリの文字列の式展開（docs/decisions/2026-12-24-binary-keys-symbols.md）
x = "\x01".b
y = "\xFF".b
p "#{x}!", "#{x}", "#{x}#{1}", "#{1}#{x}", "#{x}#{[1]}"
p "#{x}!".encoding, "#{y}".encoding, "a#{y}".encoding, "あ#{x}".encoding, "#{x}é".encoding
p "#{y}#{"a".b}", "#{nil}#{y}#{2.5}"
begin
  p "é#{y}"
rescue Encoding::CompatibilityError => e
  p e.class
end
