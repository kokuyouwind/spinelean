# StringIO#string を呼び出しの引数に直接書く形（Spinel は写しを渡す。docs/decisions/2026-12-17-stringio.md）
# spinel-bug: reports/2026-12-17-stringio-string-arg-copy.md
require "stringio"
io = StringIO.new(+"x")
p(io.string, io.write("yz"))
s = io.string
p(s, io.write("Q"))
