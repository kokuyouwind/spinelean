# 書き換えできる String のブロックなしの gsub!・gsub（docs/decisions/2026-12-22-string-block-more.md）
x = +"hello"
e = x.gsub!(/l/)
p e, e.size
p e.each { |m| m.upcase }
p x
p x.gsub!("q").each { |m| m }

y = +"hello"
g = y.gsub("l")
p g, g.to_a
p g.with_index(1) { |m, i| i.to_s + m }
p y.gsub(/[eo]/).with_index { |m, i| i.to_s }
p y

# 書き換えのない間の next は続きを読む
c = y.each_char
p c.next, c.next
c.rewind
p c.next
y << "!"
c.rewind
p c.to_a.size
