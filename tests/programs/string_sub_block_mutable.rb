# 書き換えできる String のブロックつきの sub は、呼んだときの中身の複製を置き換える（CRuby の rb_str_sub は str_duplicate した
# 複製に sub! を呼ぶ。docs/decisions/2026-12-16-string-to-c-sub-block.md）
s = +"hello"
p(s.sub("l") { |m| m.upcase })
p s
p(s.sub(/l+/) { |m| "<#{m}>" })
p(s.sub("z") { |m| m })
t = +"abc"
r = t.sub("b") { |m| t << "!"; m * 2 }
p r
p t
