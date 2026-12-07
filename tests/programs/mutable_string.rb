# 書き換えできる String（docs/decisions/2026-12-07-mutable-string.md）。`String.new`・`String.new(s)`・`dup`・リテラルに書いた
# `+"..."` が作り、`<<`・`concat`・`prepend`・`replace`・`clear` が書き換える。同じ String を指す変数・配列の要素・引数には
# 書き換えが見える。Spinel のテストの `+""` と `<<` で組み立てる書き方（Spinel ではリテラルが凍結している）。
# 仕様の証明は lean/SpinelSem/Specs/MutableString.lean
def grow(v)
  v << "x"
end

def wrap(s)
  out = String.new("<")
  out << s << ">"
  out
end

def render(items)
  io = String.new
  io << "<ul>"
  items.each { |item| io << "<li>" << item << "</li>" }
  io << "</ul>"
  io
end

def letters(n)
  s = +""
  i = 0
  while i < n
    s << (97 + i)
    i += 1
  end
  s
end

s = +""
3.times { |i| s << i.to_s }
grow(s)
p s
t = s
t << "!"
puts s
puts s.length
puts s.size
puts s == "012x!"
puts s != "012x"
d = s.dup
d << "?"
puts s
puts d
puts s == d
puts wrap("a")
puts render(["a", "b"])
puts letters(5)
n = String.new("n")
arr = [n]
n.concat("o", "p")
p arr
n.prepend(">", "-")
puts n
n.replace("new")
puts "#{n}!"
puts n + "?"
n.clear
p n.empty?
p [s, n, "lit"]
u = +"u#{1 + 1}"
u << "v"
puts u
puts [s, "y", u].join(",")
