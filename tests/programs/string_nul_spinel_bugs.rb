# String の NUL で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-11-str-nul-chr-aref.md
# Spinel の chr と s[t]・s.slice(t) は、レシーバと t を NUL で終わる C の文字列のように扱う（docs/decisions/2026-12-11-string-queries.md）
p "\0B".chr
p "a\0b"["b"]
p "a"["\0a"]
p "\tA\0\r".slice("\r")
