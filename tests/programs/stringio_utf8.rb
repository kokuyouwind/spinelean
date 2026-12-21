# UTF-8 の中身の StringIO: 位置はバイトで、文字で読む操作は文字の境目から（docs/decisions/2026-12-20-stringio-utf8.md）
require "stringio"
x = StringIO.new(+"あいう\nえお\n")
puts x.getc
p(x.pos)
p(x.read(2).bytes)
p(x.getbyte)
p(x.pos)
puts x.gets
puts x.gets.size
p(x.eof?)
x.rewind
p(x.readlines.map { |l| l.size })
x.rewind
x.each_char { |c| print c, "|" }
puts
x.seek(3)
p(x.write("か"))
puts x.string
p(x.seek(-4, 2))
puts x.read
y = StringIO.new(+"")
y.puts "日本"
y.print "語", 1
puts y.string
p(y.pos)
p(y.size)
y.rewind
p(y.grep("日本\n").size)
y.rewind
p(y.grep_v("日本\n") { |l| l.bytesize })
y.rewind
p(y.lazy.map { |l| l.size }.first(1))
p(y.pos)
z = StringIO.new(+"ab\ncd")
p(z.seek(1, 1))
p(z.pos)
p(z.seek(1, 0))
p(z.seek(0, 2))
p(z.pos)
p("1x".to_c)
p(" 2+3i  zz".to_c)
p("hello".to_c)
# 区切りが書き換えられる String の gets
sep = +"い"
y = StringIO.new(+"あいう")
puts y.gets(sep)
puts y.gets(sep)
z = StringIO.new(+"abあい")
puts z.read(2)
print z.read(3), "\n"
w = StringIO.new(+"")
w.write(z.read(3))
puts w.string
puts w.string.size
