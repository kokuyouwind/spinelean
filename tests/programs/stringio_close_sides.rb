# StringIO の片側だけ閉じる close_read・close_write と閉じた側の IOError、`(sep, limit)` の引数、ASCII 以外の Integer の ungetc
# （docs/decisions/2026-12-22-stringio-close-sides.md）。ASCII でない文字の p はロケールで変わるので puts で出す
require "stringio"
def try
  p(yield)
rescue IOError, ArgumentError => e
  puts e.message
end
x = StringIO.new(+"ab\ncd\nef")
p([x.closed?, x.closed_read?, x.closed_write?])
p(x.gets)
p(x.close_write)
p([x.closed?, x.closed_read?, x.closed_write?])
try { x.write("z") }
try { x << 3 }
try { x.puts }
try { x.puts([]) }
try { x.print("a", 1) }
try { x.putc(65) }
try { x.truncate(0) }
p(x.write)
p(x.gets)
x.ungetc("D")
p(x.read)
p(x.string)
p(x.close_read)
p([x.closed?, x.closed_read?, x.closed_write?])
try { x.read }
try { x.gets }
try { x.eof? }
try { x.each_line { |l| p(l) } }
try { x.each_byte.to_a }
try { x.map { |l| l } }
try { x.ungetbyte(65) }
try { x.seek(0) }
p([x.pos, x.size, x.lineno, x.rewind])
x.string = +"new"
p(x.closed?)
try { x.read }
y = StringIO.new(+"abc")
y.close_read
p(y.write("xy"))
p(y.string)
z = StringIO.new(+"abc")
try { z.each_char { |c| z.close_read if c == "b" } }
p(z.pos)
w = StringIO.new(+"ab\ncdef\ng")
p(w.gets(1))
p(w.gets("d", 9))
p(w.gets(nil, 2))
p(w.gets(0))
p(w.readlines(1))
w.rewind
p(w.to_a("d"))
w.rewind
p(w.entries("d", 2))
w.rewind
p(w.each_entry("d").to_a)
w.rewind
p(w.each_with_index(3).to_a)
w.rewind
w.each_with_index("e") { |l, i| p([i, l]) }
w.rewind
p(w.reverse_each("d").to_a)
w.rewind
w.reverse_each { |l| p(l) }
w.rewind
p(w.each_line("d", 3).map { |l| l.size })
w.rewind
p(w.to_h("d") { |l| [l, l.size] })
w.rewind
p(w.inject("+"))
p(w.inject("ab"))
try { w.readlines(0) }
try { w.each_line(0) { |l| p(l) } }
v = StringIO.new(+"aéあz")
puts v.gets(2)
puts v.gets(1)
v.ungetc(0x3042)
v.ungetc(233)
v.ungetc(0x1F600)
puts v.string
p(v.pos)
p(v.external_encoding.name)
p([v.internal_encoding, v.fileno, v.pid])
p(v.binmode.external_encoding.name)
s = +"aé"
s.append_as_bytes(0xC3, 0xA9, "b")
puts s
# `RETURN_ENUMERATOR` で作る Enumerator の `size` は nil
z = StringIO.new(+"aéb\ncd\n")
p [z.each_line.size, z.each_line(1).size, z.each_char.size, z.each_byte.size, z.each_codepoint.size]
