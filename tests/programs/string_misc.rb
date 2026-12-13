# 添字の代入・upto・dump・書記素などの String のメソッド（docs/decisions/2026-12-13-string-misc.md）
x = +"hello"
x["l"] = "LO"
p x
x[0] = "J"
x[-1] = "!!"
p x
x[1, 2] = "e"
x[1..2] = "ab"
p x
x[-2..] = "?"
p x
p((x[5] = "-"))
p x
r = begin
  x["zz"] = "q"
rescue IndexError
  :index_error
end
p r
r = begin
  x[9..10] = "q"
rescue RangeError
  :range_error
end
p r
y = +"a8"
p(y.upto("b1") { |v| print v, " " })
puts
"9".upto("11") { |v| print v, " " }
puts
p "a\tb\"c\#{d}\e".dump
p "hello".dedup
p "hello".encode
p "hello".scrub
p "hello".valid_encoding?
p "ab\ncd".grapheme_clusters
"xyz".each_grapheme_cluster { |c| print c, "." }
puts
z = +"ab"
p z.append_as_bytes("c", 100, 356)
p z.encode!
p z.scrub!
