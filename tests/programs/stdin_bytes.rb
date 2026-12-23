# 標準入力をバイト数で読む。文字の途中で止まった残りも、続きから読める（docs/decisions/2026-12-24-stdin-pieces.md）
# input: {}
# input: {"stdin": "\u0003abcdef\nあいう\nxyz\n"}
# input: {"stdin": "\u0002あ\n0123456789"}
# input: {"stdin": "\u0001a\u0000\u0002bc\u0000\nあ"}
# 先頭の1バイトが長さで、その後ろにその長さの中身が続く形
def packet
  n = $stdin.getbyte
  return nil if n.nil?

  body = $stdin.read(n)
  [n, body]
end

p packet
p $stdin.read(2)
p $stdin.read(0), $stdin.eof?
line = $stdin.gets
p line, line&.bytesize
$stdin.each_byte do |b|
  print b, " "
  break if b == 10 || b == 227
end
puts
p STDIN.getc
begin
  p $stdin.readbyte
  p STDIN.read(-1)
rescue EOFError, ArgumentError => e
  puts e.message
end
while (chunk = $stdin.read(4))
  p chunk.bytes, chunk.valid_encoding?
end
p $stdin.read(nil), $stdin.read(1)
