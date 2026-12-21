# StringIO の ungetc・ungetbyte・binmode と、ブロックなしの each_byte・each_char・each_codepoint・each_line
# （docs/decisions/2026-12-21-stringio-unget-enumerator.md）。ASCII でない文字の p はロケールで変わるので puts で出す
require "stringio"
x = StringIO.new(+"hello")
p(x.getc)
p(x.ungetc("H"))
p(x.read)
x.rewind
p(x.ungetc("ab"))
p(x.string)
p(x.pos)
x.pos = 7
x.ungetc("Z")
p(x.string)
p(x.pos)
p(x.ungetc(nil))
p(x.ungetc(""))
x.seek(2)
x.ungetc(65)
p(x.string)
x.ungetbyte(66)
x.ungetbyte("cd")
p(x.string)
p(x.pos)
begin
  x.ungetc(0x110000)
rescue RangeError => e
  p(e.message)
end
y = StringIO.new(+"aéあ")
p(y.getc)
puts y.getc
y.ungetc("é")
puts y.read
y.rewind
p(y.each_byte.to_a)
y.rewind
p(y.each_char.map { |c| c.bytesize })
y.rewind
p(y.each_codepoint.to_a)
y.rewind
e = y.each_char
p(y.getc)
puts e.to_a.join("|")
p(e.to_a)
z = StringIO.new(+"ab\ncd\nef")
p(z.each_line.to_a)
z.rewind
p(z.each.map { |l| l.chomp })
z.rewind
p(z.each_line("c").with_index.to_a)
w = StringIO.new(+"abc")
p(w.binmode.read)
w.rewind
p(w.getc)
p(w.string)
