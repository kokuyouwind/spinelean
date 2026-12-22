# 正規化は2回すると変わることがある（docs/decisions/2026-12-22-unicode-normalize.md）
# CRuby は、U+0F73・U+0F75・U+0F81（分解すると結合文字2つになる）を、前の結合文字と並べ替えない
s = "\u01d9\u0f73"
once = s.unicode_normalize(:nfd)
twice = once.unicode_normalize(:nfd)
p once.codepoints
p twice.codepoints
p once.unicode_normalized?(:nfd)
