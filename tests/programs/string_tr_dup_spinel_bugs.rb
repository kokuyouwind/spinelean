# tr の src に同じ文字が2度あるときに CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-12-str-tr-dup-src.md
# CRuby は src の中で最後に現れる位置の repl の文字にし、Spinel は最初の位置の文字にする（docs/decisions/2026-12-12-string-edits.md）
p "a".tr("aa", "xy")
p "abc".tr("a-ca", "xyzw")
p "hello".tr_s("ll", "xy")
