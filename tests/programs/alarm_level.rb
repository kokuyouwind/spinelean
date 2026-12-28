# 読めない呼び出し（system）があっても、そこに来ない引数については仕様を証明できる（docs/decisions/2026-12-28-late-calls.md）
def level(n) = n > 9 ? system("beep") : n * 2

puts level(3)
puts level(9)
