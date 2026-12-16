# ブロックなしの String#each_line（docs/decisions/2026-12-16-struct-regexp-string-rest.md）
s = "hello\nworld\nfoo"
p s.each_line.to_a
p s.each_line("l").to_a
p s.each_line("o\n").to_a
p s.each_line(nil).to_a
p s.each_line.size
p s.each_line.with_index.map { |l, i| [i, l.length] }
e = "ab\ncd\n".each_line
p e.next
p e.next
p "a-b-c".each_line("-").map { |v| v.upcase }
p "x\ny".each_line.map(&:upcase)
t = +"x\ny"
e2 = t.each_line
t << "\nz"
p e2.to_a
p t.each_line("y").to_a
