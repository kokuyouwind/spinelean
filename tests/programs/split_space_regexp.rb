# spinel-bug: reports/2026-12-30-split-space-extended-regexp.md
# split は、文面が空白1つの正規表現を、x の印があっても空白1文字で分ける。sub・scan・partition などでは、x の印の空白は空の正規表現
# （docs/decisions/2026-12-29-blockless-enumerable.md）
p "ab c".split(/ /x)
p " ab  c ".split(/ /x)
p " ab  c ".split(/ /mx, -1)
p " ab  c ".split(/ /ix, 2)
p "ab c".split(/ /x, 1)
p "ab c".split(Regexp.new(" ", 2), 2)
p "".split(/ /x), "   ".split(/ /x), "   ".split(/ /x, -1)
p "é à".split(/ /x), "é à".split(/ /ix)
"ab c".split(/ /x) { |s| p s }
"ab c d".split(/ /x, 2) { |s| p s }
xs = "ab c".split(/ /x)
xs[0] << "!"
p xs
# 文面がほかのときは、x の印の空白は読み飛ばす
p "ab c".split(/  /x), "ab c".split(/\ /x), "ab c".split(/ b/x), "ab c".split(/ (?#n)/x)
p "ab c".sub(/ /x, "-"), "ab c".scan(/ /x), "ab c".partition(/ /x), "ab c" =~ / /x
