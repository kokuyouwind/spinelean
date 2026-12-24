# String の添字での読み書きと、変換できない引数の例外
# （docs/decisions/2026-12-24-out-of-model.md）
def try(label)
  value = yield
  print label, ": "
  p value
rescue TypeError, RangeError, IndexError => e
  puts "#{label}: #{e.class} #{e.message}"
end

s = "hel" + "lo"
try("range") { s[1..3] }
try("exclusive") { s[1...-1] }
try("endless") { s[3..] }
try("float") { s[1.7] }
try("pair") { s[1, 2.9] }
try("nil") { s[nil] }
try("nil length") { s[0, nil] }
try("symbol") { :hello[1..2] }

t = "hel" + "lo"
t[/l+/] = "L"
p t
t[1..1] = "EE"
p t
try("store integer") { t[0] = 1 }
try("store nil") { t[0, 1] = nil }
try("store at nil") { t[nil] = "a" }
try("store far") { t[9] = "a" }
try("store far range") { t[9..] = "a" }
try("store no match") { t[/x/] = "a" }
try("store no group") { t[/h/, 2] = "a" }
try("slice! range") { t.slice!(1..2) }
try("slice! pair") { t.slice!(0, 1) }
p t
