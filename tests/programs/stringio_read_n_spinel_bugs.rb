# StringIO#read(n) は ASCII-8BIT の String を返す（Spinel は UTF-8。docs/decisions/2026-12-20-stringio-utf8.md）
# spinel-bug: reports/2026-12-20-stringio-read-n-binary.md
require "stringio"
x = StringIO.new(+"あい")
r = x.read(3)
p(r.bytes)
p(r.size)
