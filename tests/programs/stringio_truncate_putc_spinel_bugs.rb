# StringIO#truncate で長くする形と、256 以上の Integer の putc（docs/decisions/2026-12-17-stringio.md）
# spinel-bug: reports/2026-12-17-stringio-truncate-putc.md
require "stringio"
io = StringIO.new(+"ab")
p(io.truncate(4))
p(io.string)
p(io.size)
io.rewind
p(io.putc(321))
p(io.putc(66 + 512))
p(io.string)
