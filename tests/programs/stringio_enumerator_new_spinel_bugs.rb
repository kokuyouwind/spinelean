# spinel-bug: reports/2026-12-22-stringio-enumerator-eager.md
# ブロックなしで StringIO の Enumerator を作るところ。CRuby は `each`・`each_line` だけが作る前に読む側を確かめ、ほかは作るだけで何も読まない。
# Spinel は `each`・`each_line` を確かめずに作り、`map`・`each_entry` などは作るときに終わりまで読む（docs/decisions/2026-12-22-stringio-close-sides.md）。
require "stringio"
def try
  yield
rescue EOFError => e
  puts "EOFError: " + e.message
rescue IOError => e
  puts "IOError: " + e.message
end
x = StringIO.new(+"ab\ncd\n")
e = x.map
p(x.pos)
x.each_entry("b")
p(x.pos)
x.reverse_each
p(x.pos)
p(e.with_index.map { |l, i| [i, l] })
p(x.pos)
x.rewind
x.close_read
try { x.each_line; puts "made" }
try { x.each; puts "made" }
try { x.each_line("b", 1); puts "made" }
try { x.each_line(0); puts "made" }
try { x.each_char; puts "made" }
try { x.map; puts "made" }
try { x.each_entry("b"); puts "made" }
try { x.each_with_index("b", 1); puts "made" }
try { x.each_entry("b").to_a }
try { x.reverse_each.to_a }
try { x.to_a("b") }
