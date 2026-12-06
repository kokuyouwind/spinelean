# spinel-refuses: ブロックなしの map・with_index に続く each_slice を Spinel が断る
# 段階126: Enumerator を受け手にした each_slice の Enumerator の next のうち、Spinel がコンパイルを断る形を含むもの
# （docs/decisions/2026-12-07-enumerator-chain-next.md）
m = 4.times.map.each_slice(3)
p m.next
p m.next
x = 3.times.with_index(1).each_slice(2)
p x.next
p x.next
a = [1, 2, 3, 4]
y = a.each.each_slice(2)
p y.size
