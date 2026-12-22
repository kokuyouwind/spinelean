# 壊れた UTF-8 と ASCII-8BIT の文字列の unicode_normalize（docs/decisions/2026-12-22-unicode-normalize.md）
bad = "\u00e9".byteslice(0, 1)
begin
  bad.unicode_normalize
rescue ArgumentError => e
  puts e.message
end
begin
  bad.unicode_normalized?(:nfd)
rescue ArgumentError => e
  puts e.message
end
begin
  "\u00e9".b.unicode_normalize
rescue Encoding::CompatibilityError => e
  puts e.message
end
