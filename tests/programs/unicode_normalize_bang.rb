# 書き換えできる String の unicode_normalize（docs/decisions/2026-12-22-unicode-normalize.md）
s = +"e\u0301"
t = s
r = s.unicode_normalize!
p r.codepoints
p t.codepoints
r << "x"
p s.codepoints
s.unicode_normalize!(:nfd)
p t.codepoints

# 新しい String を返す
u = s.unicode_normalize
u << "!"
p u.codepoints
p s.codepoints

v = +"abc"
v.unicode_normalize!(:nfkc) << "d"
p v
