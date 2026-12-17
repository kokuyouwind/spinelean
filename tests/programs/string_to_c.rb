# String#to_c（complex.c の parse_comp。docs/decisions/2026-12-16-string-to-c-sub-block.md）
# Spinel（固定版）と CRuby で同じになる、数字・符号・i・空白だけの文字列
["", "1", "-1", "+i", "-i", "i", "3i", "1+2i", "1-2i", "1+2", "1+i", "  1+2i  ", "-", "+", "-0", "12-34i", "1+-2i"].each do |s|
  p s.to_c
end
begin
  p "1/0".to_c
rescue ZeroDivisionError => e
  p e.message
end
