# spinel-bug: reports/2026-12-13-str-encode-self.md
# Spinel の引数なしの encode は受け手そのものを返す（CRuby は複製）
y = +"ab"
z = y.encode
y << "!"
p z
