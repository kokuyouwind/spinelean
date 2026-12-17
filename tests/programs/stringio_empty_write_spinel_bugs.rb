# 中身の終わりより後ろの位置で空の文字列を書く StringIO（docs/decisions/2026-12-17-stringio.md）
# spinel-bug: reports/2026-12-17-stringio-empty-write-pad.md
require "stringio"
s = +"ca"
io = StringIO.new(s)
io.pos = 4
p(io.write(""))
p(s)
io << ""
io.print("")
p(io.string)
p(io.size)
