# StringIO は Enumerable を include している（Spinel の is_a? は false。docs/decisions/2026-12-17-stringio.md）
# spinel-bug: reports/2026-12-17-stringio-is-a-enumerable.md
require "stringio"
io = StringIO.new(+"a\nb\n")
p(io.is_a?(StringIO))
p(io.is_a?(Enumerable))
p(io.map { |l| l.chomp })
