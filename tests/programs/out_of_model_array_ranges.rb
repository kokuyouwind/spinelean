# 配列の Range・2つの引数・Float の添字での読み書きと、変換できない引数の例外
# （docs/decisions/2026-12-24-out-of-model.md）
def try(label)
  value = yield
  print label, ": "
  p value
rescue TypeError, RangeError, IndexError => e
  puts "#{label}: #{e.class} #{e.message}"
end

def fresh = [10, 20, 30, 40, 50]

xs = fresh
try("inclusive") { xs[1..3] }
try("exclusive") { xs[1...-1] }
try("endless") { xs[2..] }
try("beginless") { xs[..1] }
try("past the end") { xs[7..9] }
try("at the end") { xs[5..] }
try("pair") { xs[-2, 5] }
try("float index") { xs[1.9] }
try("float ends") { xs[0.5..2.5] }
try("nil index") { xs[nil] }
try("string index") { xs["1"] }
try("symbol length") { xs[0, :a] }
try("values_at") { xs.values_at(0, 2..3, 9, -1) }

ys = fresh
ys[1..2] = [7, 8, 9]
p ys
ys[0, 2] = 5
p ys
ys[6..7] = [1, 2]
p ys
try("store range") { ys[-20..2] = 0 }
try("store length") { ys[0, -1] = 0 }

zs = fresh
try("slice! range") { zs.slice!(1..2) }
try("slice! pair") { zs.slice!(1, 5) }
try("slice! miss") { zs.slice!(9..10) }
p zs

p ["a", "b"].sum("")
try("sum of strings") { ["a", "b"].sum }
