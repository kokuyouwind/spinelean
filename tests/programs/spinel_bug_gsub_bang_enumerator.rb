# spinel-bug: reports/2026-12-22-gsub-enumerator-replace.md
# 書き換えできる String の gsub! の Enumerator の to_a・map など（CRuby は C の関数の値 nil で置き換えるので、一致したところが消える。
# docs/decisions/2026-12-22-sort-enumerator-rest.md）
x = +"hello"
p x.gsub!("l").to_a
p x
x = +"banana"
p x.gsub!("an").map { |m| m.upcase }
p x
x = +"hello"
p x.gsub!("l").select { |m| m == "l" }
p x
x = +"hello"
p x.gsub!("l").sort
p x
