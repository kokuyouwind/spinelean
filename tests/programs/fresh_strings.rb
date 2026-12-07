# 計算した文字列を書き換える（docs/decisions/2026-12-07-fresh-strings.md）

class Cookie
  attr_reader :lines

  def initialize
    @lines = []
  end

  def add(name, value)
    line = name + "=" + value
    line << "; HttpOnly"
    @lines.push(line)
  end
end

def each_opt
  yield "a" + ""
end

c = Cookie.new
c.add("sid", "42")
c.add("theme", "dark")
c.lines.each { |l| puts l }

n = 3
s = "n#{n}"
t = s
t << "!"
puts s

h = {}
each_opt { |v| h[:name] = v }
h[:name] << "x"
p h

k = "k" + "1"
counts = {}
counts[k] = 1
k << "2"
counts[k] = 2
p counts
p counts.key?("k12")

u = +"ab"
w = u.to_s
w << "c"
p u

x = "hello" + ""
x.insert(0, "[")
x.insert(-1, "]")
x.insert(3, "-")
x.insert(-3, "_")
puts x

y = "Abc" * 2
p y.upcase!
p y.upcase!
p y.downcase!
puts y

w = "ab" + "c"
r = w.each_char { |ch| w << ch.upcase if w.size < 5; puts ch }
r << "!"
puts w
