# 空行で分ける lines("") と、"\r" の混じった段落、実行時に決まる区切り（docs/decisions/2026-12-25-misfit-calls.md）
def cut(s, sep, chomp) = s.lines(sep, chomp: chomp)

["a\n\nb\nc\n", "a\r\n\r\nb\r\n", "a\n\r\n\n\nb", "\n\n\nx\n\n", ""].each do |s|
  p s.lines(""), s.lines("", chomp: true)
  ["", "\n", "b", nil].each { |sep| p cut(s, sep, true), cut(s, sep, false) }
end

r = []
"one\n\ntwo\n\n\nthree".each_line("", chomp: true) { |l| r << l.upcase }
p r
