# String#unpack・unpack1 で Spinel が CRuby と違うもの（意味論は CRuby に合わせる。docs/decisions/2026-12-15-string-unpack.md）
# spinel-bug: reports/2026-12-15-unpack-format-checks.md
def t
  p yield
rescue ArgumentError => e
  puts "ArgumentError: " + e.message
rescue RangeError => e
  puts "RangeError: " + e.message
end
# unpack1 は最初の値で返るので、後ろの書式の誤りは例外にならない
t { "abc".unpack1("C x9") }
# 厳密な base64（m0）は、= で埋めていない入力を ArgumentError にする
t { "aGVsbG8".unpack("m0") }
# 修飾子の誤り
t { "abc".unpack("C_") }
t { "abc".unpack("s<>") }
# ブロックつきの unpack を break で抜けた値
t { "abc".unpack("C*") { |v| break v * 2 } }
# 数が足りない整数の書式の nil は配列の末尾に置くだけで、unpack1 の値にもブロックにも渡さない
t { "a".unpack1("sC") }
n = 0
"a".unpack("C3") { |v| n += 1 }
p n
# 数のない @ は @0
t { "b29v".unpack("@ H*") }
# 数の 0 の後ろの書式
t { "dbZ+A=Z9".unpack("M*h0 s0c2") }
