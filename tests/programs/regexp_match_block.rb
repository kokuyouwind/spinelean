# Regexp のブロックつきの match・~・timeout（docs/decisions/2026-12-16-struct-regexp-string-rest.md）
r = /l+/
p r.match("hello") { |m| m[0].length }
p r.match("abc") { |m| 1 }
p r.match("hello", 3) { |m| m.pre_match }
p(/(\d)(\d)/.match("a12b") { |m| m.captures })
y = 0
p r.match("hello") { |m| y += 1 }
p y
p(~r)
p(~/x/)
p r.timeout
p(/a/i.timeout)
