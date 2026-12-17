# StringIO の読み書き・位置・行番号・Enumerable（docs/decisions/2026-12-17-stringio.md）
require "stringio"
x = StringIO.new(+"hello\nworld\nfoo")
p(x.gets)
p(x.pos)
p(x.lineno)
p(x.read(2))
p(x.read)
p(x.read)
p(x.read(2))
p(x.eof?)
x.rewind
p(x.getc)
p(x.getbyte)
p(x.readchar)
p(x.readbyte)
p(x.gets("or"))
p(x.gets(nil))
p(x.gets)
x.rewind
p(x.readlines)
p(x.lineno)
x.rewind
x.each_line("o") { |l| p(l) }
x.rewind
p(x.map { |l| l.size })
x.rewind
p(x.first)
p(x.to_a)
s = +"abc"
z = StringIO.new(s)
z.puts("x", 1)
z.print("q", :r)
p(z.putc("ab"))
p(z.putc(65))
p(s)
p(z.write("1", 2))
z << "end" << 7
p(s)
p(z.size)
p(z.truncate(3))
p(s)
p(z.pos)
z.pos = 1
p(z.read(1))
p(z.seek(9))
p(z.write("Z"))
p(s)
p(z.tell)
z.puts([1, [2, nil]], [])
p(z.string)
w = StringIO.new
w.puts
w.write("a\nb")
w.rewind
p(w.readlines("b"))
begin
  w.readline
rescue EOFError => e
  p(e.message)
  p(e.is_a?(IOError))
end
p(w.sync)
p(w.isatty)
p(w.close)
p(w.closed?)
