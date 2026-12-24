# 名前が実行時に決まる send・__send__・public_send と、値としての Symbol#to_proc（docs/decisions/2026-12-24-runtime-send.md）

class Shape
  attr_accessor :size
  def initialize(size) = @size = size
  def on_open(x) = "open #{x}"
  def on_close(*xs) = "close #{xs.size}"
  def each_side
    yield size
    yield size + 1
  end
  def kept(&blk) = blk ? blk.call(size) : :none
  def dispatch(kind, *args) = send("on_#{kind}", *args)
end

def shout(x) = "#{x}!"

def ask(o, m, *args, &blk) = o.__send__(m, *args, &blk)

s = Shape.new(3)
# 式展開で作る名前と、`x=`
p s.dispatch(:open, 1), s.dispatch("close", 1, 2)
[[:size=, 5], [:size]].each { |m, *args| p s.send(m, *args) }

# 組み込みの値と、演算子
[[[3, 1, 2], :sort], ["abc", :upcase], [{ a: 1 }, :keys], [7, :succ]].each { |o, m| p o.send(m) }
%w[+ - * <].each { |op| p 7.public_send(op, 2) }

# ブロックと、トップレベルの関数
%i[each_side kept].each { |m| ask(s, m) { |x| p x } }
p ask(s, :kept), send([:shout, :puts][0], "hi")

# 引数の数の誤り
begin
  s.send([:on_open, :size][0])
rescue ArgumentError => e
  p e.class
end

# 値としての Symbol#to_proc
p [:upcase, :size].map { |k| k.to_proc.call("abc") }
p ["a", "b"].map(&:upcase.to_proc)
