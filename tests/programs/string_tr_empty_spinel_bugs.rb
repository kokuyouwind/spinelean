# 空の String の delete・tr と、tr!・tr_s! の値で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-12-str-tr-dup-src.md
# CRuby は空の String の delete・tr・tr_s では引数を読まずに "" を返し、Spinel は誤った範囲を ArgumentError にする
# （docs/decisions/2026-12-12-string-edits.md）
begin
  p "".tr("c-a", "x")
rescue ArgumentError
  puts "ArgumentError"
end
begin
  p "".delete("c-a")
rescue ArgumentError
  puts "ArgumentError"
end
# tr!・tr_s! は、src の集合に入る文字があれば同じ文字に写しても自分を返す（CRuby）。Spinel は中身が変わらなければ nil
p((+"ab").tr!("b", "b"))
p((+"ab").tr_s!("a-b", "a-b"))
