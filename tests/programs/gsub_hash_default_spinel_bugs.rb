# spinel-bug: reports/2026-12-13-gsub-hash-new-default.md
# gsub の置き換えに Hash.new(既定値) で作った Hash を渡すと、CRuby はない鍵に既定値を使う。Spinel は TypeError
h = Hash.new("?")
p "xyz".gsub(/[xz]/, h)
