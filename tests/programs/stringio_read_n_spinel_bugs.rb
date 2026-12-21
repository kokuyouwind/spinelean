# StringIO#read(n) は ASCII-8BIT の String を返す（docs/decisions/2026-12-20-stringio-utf8.md。Spinel は 3e1072e301 で直った）
require "stringio"
x = StringIO.new(+"あい")
r = x.read(3)
p(r.bytes)
p(r.size)
# 読んだものが ASCII だけでも ASCII-8BIT（inspect は \x00）
y = StringIO.new(+"é\0a")
y.seek(2)
p(y.read(1))
