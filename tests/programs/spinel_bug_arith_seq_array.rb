# spinel-bug: reports/2026-12-04-arith-seq-array.md
# 段階81: Spinel はブロックなしの step が返す ArithmeticSequence を配列として作る。配列との == が true になり、
# Float の列の first が Float になり、each_with_index が元の Range ではなく配列を返す
s = 1.step(10, 3)
p(s == [1, 4, 7, 10])
p((-1).step(-11.87, -4).first)
x = (1..10).step(3).each_with_index { |v, i| v + i }
p x
