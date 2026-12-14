# Integer() が読めない文字列の ArgumentError のメッセージ（意味論は CRuby に合わせる。docs/decisions/2026-12-14-kernel-conversions.md）
# spinel-bug: reports/2026-12-14-integer-conv-message.md
begin
  Integer("1\t2")
rescue ArgumentError => e
  p e.message
end
begin
  Integer("+", 1)
rescue ArgumentError => e
  p e.message
end
