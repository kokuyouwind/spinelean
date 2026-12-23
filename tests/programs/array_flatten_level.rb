# Array#flatten・flatten! の深さは C の int（CRuby の NUM2INT）。範囲の外は RangeError（docs/decisions/2026-12-23-cruby-mismatches.md）
def lvl(x) = x
def try(label)
  print label, ": "
  p yield
rescue RangeError => e
  puts "RangeError #{e.message}"
end
a = [[1, [2, [3]]], 4]
try("1") { a.flatten(lvl(1)) }
try("0") { a.flatten(lvl(0)) }
try("-1") { a.flatten(lvl(-1)) }
try("int max") { a.flatten(lvl(2147483647)) }
try("int min") { a.flatten(lvl(-2147483648)) }
try("over") { a.flatten(lvl(2147483648)) }
try("under") { a.flatten(lvl(-2147483649)) }
try("long max") { a.flatten(lvl(9223372036854775807)) }
try("flat") { [1, 2].flatten(lvl(2147483648)) }
try("bang flat") { [1, 2].flatten!(lvl(2147483648)) }
try("bang over") { a.flatten!(lvl(2147483648)) }
p a
try("bang 1") { a.flatten!(lvl(1)) }
p a
