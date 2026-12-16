# ブロックなしの gsub(pat) は Enumerator（docs/decisions/2026-12-16-string-to-c-sub-block.md）
x = "hello world"
p x.gsub("l").to_a
p x.gsub(/o./).to_a
p(x.gsub("o").each { |m| m.upcase })
p x.gsub("l").size
e = x.gsub(/l/)
p e.next
p e.next
p x.gsub("z").to_a
p x.gsub("l").with_index.map { |m, i| "#{m}#{i}" }
