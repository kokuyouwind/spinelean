# 組み込みのメソッドに渡すキーワード引数
require "stringio"

[2.5, -2.5, 3.5, 0.125, -0.045, 1234.5].each do |x|
  p x.round(half: :even), x.round(half: :down), x.round(2, half: :even), x.round(2, half: "down")
end
[15, 25, -25, 26].each { |n| p n.round(-1, half: :even), n.round(-1, half: :down), n.round(-1, half: :up) }
p Rational(25, 100).round(1, half: :even), Rational(5, 2).round(half: :down)

def rounded(x, mode)
  x.round(half: mode)
rescue ArgumentError => e
  e.message
end

p rounded(2.5, nil), rounded(2.5, :even), rounded(2.5, :odd)

text = "a,b\r\nc\n\nd\r"
p text.lines(chomp: true), text.lines(",", chomp: true), text.lines(chomp: false).size
text.each_line(chomp: true) { |line| p line }
p text.each_line(chomp: true).with_index.map { |line, i| "#{i}#{line}" }
io = StringIO.new("x\ny\nz")
p io.gets(chomp: true), io.readline(chomp: true), io.readlines(chomp: true)

p "abcd".unpack1("a2", offset: 1), "abcd".unpack("C*", offset: 3)
begin
  "abcd".unpack1("a", offset: 5)
rescue ArgumentError => e
  puts e.message
end

p Rational("1/3", exception: false), Rational("x", exception: false), Complex("1+2i", exception: false)

opts = {}
row = [1]
row.push(2, **opts)
opts = { k: 3 }
row.push(**opts)
row.push(*[4], z: 5)
p row

p format("%<name>-6s|%<n>05.1f|%{name}", name: "ab", n: 2.25)

Point = Struct.new(:x, :y, keyword_init: true) do
  def sum = x + y
end
p Point.new(x: 1, y: 2).sum, Point.new(y: 5, x: 4), Point.new(x: 3)
begin
  Point.new(x: 1, z: 2)
rescue ArgumentError => e
  puts e.message
end
Pair = Struct.new(:left, :right)
p Pair.new(left: 1, right: 2)
