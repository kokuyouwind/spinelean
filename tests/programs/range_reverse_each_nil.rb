# 段階114: 端のない Range の reverse_each（CRuby の range_reverse_each。docs/decisions/2026-12-06-select-exc.md）
# 始まりのない Range の終わりが Integer なら、終わり（端を含まなければその1つ前）から1ずつ減らして渡し続ける（break で止める）。
# 終わりのない Range と、終わりが Float の Range の形は range_reverse_each_more.rb（Spinel はコンパイル時に断る）

r = []
(..5).reverse_each { |x| break if x < 3; r << x }
p r

acc = []
(...4).reverse_each { |x| break if x < -1; acc << x }
p acc

n = 0
v = (..10).reverse_each { |x| n += x; break n * 2 if x <= 8 }
p n
p v

