# spinel-bug: reports/2026-12-19-broken-utf8-no-error.md
# 壊れた UTF-8 の String（docs/decisions/2026-12-19-byte-strings.md）。CRuby 4.0.4 は文字を読むメソッドで ArgumentError、
# 両端の空白を見る rstrip で Encoding::CompatibilityError にする。Spinel は例外にせずバイトのまま処理を続ける
t = "あいう".byteslice(0, 4)
p t.valid_encoding?
begin
  p t.count("a")
rescue ArgumentError => e
  p e.message
end
begin
  p t.tr("a", "b")
rescue ArgumentError => e
  p e.message
end
begin
  p t.delete("a")
rescue ArgumentError => e
  p e.message
end
begin
  p t.squeeze
rescue ArgumentError => e
  p e.message
end
begin
  p t.upcase
rescue ArgumentError => e
  p e.message
end
begin
  p t.swapcase
rescue ArgumentError => e
  p e.message
end
begin
  p t.rstrip
rescue Encoding::CompatibilityError => e
  p e.message
end
puts t.scrub("?")
