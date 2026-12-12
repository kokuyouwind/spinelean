# ブロックをとる String のメソッド（docs/decisions/2026-12-12-string-blocks.md）
s = "ab\ncd\n\nef"
r = s.each_byte { |b| print b, " " }
p r
r = s.bytes { |b| print b, " " }
p r
r = s.each_codepoint { |c| print c, " " }
p r
r = s.codepoints { |c| print c, " " }
p r
p(s.chars { |c| print c })
p(s.each_line { |l| p l })
p(s.lines { |l| p l })
p(s.each_line("cd") { |l| p l })
p(s.each_line(nil) { |l| p l })
p s.lines("c")
p "abcabc".lines("bc")
p "".lines(nil)
p "".lines("x")
p("a,b,,".split(",") { |w| p w })
p("a b  c ".split { |w| p w })
p("abcb".scan("b") { |w| p w })
p("abc".gsub("b") { |w| w * 3 })
p("abc".gsub("") { "-" })
p("abc".gsub("b") { :s })
p("abc".gsub("b") { nil })
p("abc".gsub("b") { 1.5 })
p("abc".gsub("b") { [1, "x"] })
p("abcb".sub("b") { |w| w + "!" })
p("abc".sub("z") { 1 })
p("abc".sub("") { 1 })
# break の値はブロックを渡した呼び出しの値
p("abc".each_byte { |b| break b * 2 if b == 98 })
p("a\nb\n".each_line { |l| break l })
# 書き換えできる String: each_line・chars は呼んだときの中身、each_byte・bytes はいまの中身を読む
x = +"ab\ncd"
r = x.each_line { |l| x << "z\n" if x.size < 9; p l }
p r
x = +"abc"
r = x.chars { |c| x << "q" if x.size < 5; p c }
p r
n = 0
x = +"abc"
x.each_byte { |b| n += b }
p n
