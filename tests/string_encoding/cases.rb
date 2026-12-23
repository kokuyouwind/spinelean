# harness/string_encoding.rb の解析の抜け道を手で書いた例（harness/string_encoding_check.rb --analysis が、1つずつ CRuby で動かす）。
# UTF-8 でない String が、引数・要素・Proc・書き換えなどを通って別の所から出てくるもの。"# ---" で区切る
# ---
x = y = []
y << 1.to_s
puts x[0].encoding
# ---
s = "a"
case 1.to_s
in String => s
  puts s.encoding
end
# ---
def mut(t) = t.replace(1.to_s)
s = +"abc"
mut(s)
puts s.encoding
# ---
h = Hash.new { |hh, k| hh[k] = k.to_s }
puts h[1].encoding
# ---
a = ["x"]
a.map!(&:to_s)
b = [1]
b.map! { |x| x.to_s }
puts b[0].encoding
puts a[0].encoding
# ---
puts :abc[0].encoding
s = :abc
puts s[0].encoding
puts [:ab, "c"].first[0].encoding
# ---
f = ->(x) { x.encoding }
puts f.call(1.to_s)
puts f.("a")
# ---
class P
  attr_accessor :n
end
q = P.new
q.n = 1.to_s
puts q.n.encoding
# ---
S = Struct.new(:n)
q = S.new(1.to_s)
puts q.n.encoding
puts S.new("a").n.encoding
# ---
def g
  yield 1.to_s
end
g { |s| puts s.encoding }
# ---
a, b = 1.to_s, "x"
puts a.encoding
puts b.encoding
# ---
begin
  raise "a#{1}"
rescue => e
  puts e.message.encoding
end
begin
  1 / 0
rescue => e
  puts e.message.encoding
end
# ---
def f(s = 1.to_s) = s.encoding
puts f
puts f("a")
# ---
x = "a,b"
x =~ /a/
puts $~[0].encoding
puts 12.to_s.split("").map { |c| c.encoding.name }.join(",")
puts ["a", 1.to_s].max.encoding
# ---
x = nil
x ||= 1.to_s
puts x.encoding
y = "a"
y &&= 2.to_s
puts y.encoding
# ---
s = "a"
[1].each { s = 1.to_s }
puts s.encoding
i = 0
t = "z"
while i < 2
  puts t.encoding if i == 1
  t = i.to_s
  i += 1
end
# ---
class Q
  def to_s = 1.to_s
  def name = 2.to_s
end
puts Q.new.to_s.encoding
puts Q.new.name.encoding
puts "#{Q.new}".encoding
puts "#{Q.new}#{Q.new}".encoding
# ---
s = +"é1"
puts s[1].encoding, (1.to_s + "é").encoding
u = 1.to_s + "é"
puts u[0].encoding
v = 1.to_s
v += "é"
puts v[0].encoding
# ---
$g = 1.to_s
puts $g.encoding
C = 2.to_s
puts C.encoding
for z in [1.to_s] do puts z.encoding end
# ---
s = "abc".b
puts s.encoding, s[0].encoding, (s + "a").encoding
t = "abc".unpack1("a2")
puts t.encoding
# ---
o = []
p2 = o
[1].each { |i| o << i.to_s }
puts p2[0].encoding
# ---
o = [[]]
o[0] << 1.to_s
puts o[0][0].encoding
q = []
q.push(q2 = [])
q2 << 1.to_s
puts q[0][0].encoding
# ---
require "stringio"
i = StringIO.new(+"")
i.write(1.to_s)
puts i.string.encoding
i.puts(3)
puts i.string.encoding
j = StringIO.new(+"ab")
puts j.read(1).encoding
puts StringIO.new(1.to_s).external_encoding
# ---
s = "é"
m = s.sub("é", 1.to_s)
puts m.encoding
puts "abc".sub("b") { 1.to_s }.encoding, "abc".sub("abc") { 1.to_s }.encoding
puts "a-b".tr("-", 1.to_s).encoding, ("" + 1.to_s).encoding, "".ljust(3, 1.to_s).encoding
# ---
puts [1, 2].inject("") { |a, b| a + b.to_s }.encoding
puts [1, 2].sum("") { |b| b.to_s }.encoding
puts ["a"].each_with_object([]) { |x, acc| acc << x.length.to_s }[0].encoding
puts [3].group_by { |x| x.to_s }.keys[0].encoding
puts({ 1 => 2 }.to_h { |k, v| [k.to_s, v] }.keys[0].encoding)
# ---
class String
  def me = self
end
puts 1.to_s.me.encoding
puts "a".me.encoding
# ---
def r(x)
  return 1.to_s if x
  "a"
end
puts r(true).encoding
puts [1].each { |x| break x.to_s }.encoding
puts [1].map { |x| next x.to_s }[0].encoding
puts (true && 1.to_s).encoding
puts (if 1 > 2 then "a" else 1.to_s end).encoding
# ---
s = +"abc"
t = s
t.replace(12.to_s)
puts s.encoding
# ---
a = ["z"]
a[0] = 1.to_s
puts a[0].encoding
b = ["z"]
b.fill(1.to_s)
puts b[0].encoding
c = ["z"]
c.concat([1.to_s])
puts c.last.encoding
# ---
module M
  def self.k(x) = x
end
puts M.k(1.to_s).encoding
puts method(:puts).name.to_s.encoding
# ---
puts __FILE__.encoding
puts "a".then { |x| 1.to_s }.encoding
puts "abc".clamp("b", 5.to_s + "a").encoding
puts "a".tap { |x| x.to_s }.encoding
puts [1, "a"].map(&:to_s).first.encoding
puts "%s" % 1.to_s, ("%s" % 1).encoding
# ---
class W
  def ==(o)
    puts o.encoding
    true
  end
end
[W.new].include?(1.to_s)
f = ->(x) { puts x.encoding }
f[2.to_s]
# ---
puts [+"a"].each { |s| s.replace(1.to_s) }[0].encoding
puts (+"a").tap { |s| s.replace(1.to_s) }.encoding
x = while true do break 1.to_s end
puts x.encoding
puts [1.to_s, "a"].map { |q| q }[1].encoding
# ---
puts Integer.name.encoding, 3.class.to_s.encoding, "a".class.name.encoding
e = "a".encoding.name
puts e.encoding
# ---
class R
  attr_reader :key
  def initialize(k) = @key = k
end
begin
  { 1 => 2 }.fetch(3.to_s)
rescue KeyError => e
  puts e.key.encoding
end
puts R.new("a").key.encoding
# ---
class T
  def initialize(v) = @v = v
  def each
    yield @v
    self
  end
end
T.new(1.to_s).each { |x| puts x.encoding }
def twice(a)
  yield a
  yield 2.to_s
end
twice("a") { |x| puts x.encoding }
def ret_block = yield
puts ret_block { 1.to_s }.encoding
def early(a)
  return a.to_s if a > 1
  "x"
end
puts early(3).encoding
# ---
class V
  include Enumerable
  def initialize(v) = @v = v
  def each
    yield @v
  end
end
V.new(1.to_s).map { |x| puts x.encoding }
puts V.new(1.to_s).first.encoding, V.new("a").to_a[0].encoding
# ---
class L
  def initialize(v) = @v = v
  def to_a = [@v]
  def to_ary = [@v, "z"]
  def to_str = @v
end
a, b = L.new(1.to_s)
puts a.encoding, b.encoding
puts ("a" + L.new(1.to_s)).encoding, (1.to_s + L.new("a")).encoding
# ---
"08".upto("11") { |s| puts s.encoding }
puts ("08".."11").to_a[0].encoding
x = "1"
y = "3"
(x..y).each { |s| puts s.encoding }
# ---
"ab".unpack("a1 a1") { |s| puts s.encoding }
puts ("" + 0x81.chr).encoding, "ab".chr.encoding
# ---
foo = ->(x) { x }
foo.call(1.to_s)
v = Array.new(2) { |i| i.to_s }
puts v[0].encoding
# ---
h3 = { "x" => 1 }
e3 = h3.transform_keys!
e3.each { |k| k.length.to_s }
puts h3.keys[0].encoding
puts ["a"].map.each { |x| 1.to_s }[0].encoding
# ---
def kb(t, &b) = t.transform_keys!(&b)
h = { "a" => 1 }
kb(h) { |x| 1.to_s }
puts h.keys[0].encoding
# ---
class Packet2
  def unpack = 1
end
"ab".unpack("a1 a1") { |s| puts s.encoding }
# ---
class Sink
  def write(*a)
    a.each { |s| $stderr.puts "" if s.nil?; @l = s }
    1
  end

  def l = @l
end
k = Sink.new
o = $stdout
$stdout = k
puts "x"
$stdout = o
puts k.l.encoding
# ---
MIXED2 = [[1, 2], "s"].freeze
puts MIXED2.map { |m| m.class.to_s }[0].encoding
puts MIXED2.map { |m| m }[1].encoding
# ---
rnd = Random.new(1)
puts rnd.bytes(3).encoding
# ---
puts ["a", "b"].inject { _1 + _2 }.encoding
puts [1, 2].inject("") { _1 + _2.to_s }.encoding
# ---
class NewF
  attr_reader :v
  def initialize(x) = @v = x
  def self.new(n) = super(n.to_s)
end
puts NewF.new(1.5).v.encoding
# ---
class NewG
  def self.new(n) = puts(n.encoding)
end
NewG.new(1.to_s)
# ---
RecA = Struct.new(:a)
class RecB < RecA; end
class RecC < RecB; end
puts RecC.new(1.to_s).a.encoding
# ---
class Pusher < Array
  def add(x) = push(x.to_s)
  def first_enc = self[0].encoding
end
q = Pusher.new
q.add(1)
puts q.first_enc
# ---
class Pusher2 < Array
  def push(x) = super(x.to_s)
  def first_enc = self[0].encoding
end
q = Pusher2.new
q.push(1)
puts q.first_enc
# ---
class Label3; end
nm = Label3.name
puts nm.encoding, Label3.to_s.encoding
# ---
module Q4
  SEPARATOR = +"::"
end
class File
  def self.twice(x) = [x, x]
end
sp = File::SEPARATOR
puts sp.encoding, Q4::SEPARATOR.encoding
# ---
x = "a,b".split(",").map { |y| y.strip }.join
puts x.encoding, "".split(",").join.encoding, [1, "a"].map { |y| y.to_s }.join.encoding
# ---
x = "a".split(",").map { |y, z| z.to_s }.join
puts x.encoding
# ---
zs = "a".split(",")
zs.unshift(1)
puts zs.join.encoding, zs.map { |y| y }.join.encoding
# ---
x = "a,b".split(",").map { |y| break 1 }.to_s
puts x.encoding, "a,b".split(",").map { |y| next 1.to_s }.join.encoding
# ---
b = "".b
b << 65 << "K"
puts b.encoding, (b + "x").encoding
b << "é"
puts b.encoding
# ---
puts 65.chr.encoding, 65.chr("UTF-8").encoding, 65.chr(Encoding::US_ASCII).encoding, "a".inspect.encoding, 1.inspect.encoding
puts ["a", 1].join.encoding, [1, "a"].join.encoding, [1, 2].join(",").encoding, [1.to_s, "a"].join.encoding, ["a".b, "b"].join.encoding
# ---
class String
  def chars = [1.to_s]
end
puts "a".chars.join.encoding
