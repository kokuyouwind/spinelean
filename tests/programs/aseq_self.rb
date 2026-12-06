# spinel-bug: reports/2026-12-04-arith-seq-array.md
# 段階112: ブロックなしの step が返す ArithmeticSequence を、ブロックの中で同じ列の next を呼びながら回す
# （docs/decisions/2026-12-06-aseq-self.md）。map・select・reject・filter_map は覚えた内部の配列を最初に読むだけなので、
# 列の値を順にブロックに渡し続ける。i 回目のブロックの e.next は、そのとき渡された値と同じ値を返す。
# Spinel はこの列を配列として作るので、next が NoMethodError になる（T25）

# 値と next の値の積（値の 2 乗）を集める
def aseq_sq(a, b, s)
  e = a.step(b, s)
  e.map { |x| x * e.next }
end

# next の値が正の値を残す
def aseq_pos_by_next(a, b, s)
  e = a.step(b, s)
  e.select { |x| e.next > 0 }
end

# next の値が正の値を除く
def aseq_nonpos_by_next(a, b, s)
  e = a.step(b, s)
  e.reject { |x| e.next > 0 }
end

# 正の値について、値と next の値の和（値の 2 倍）を集める。next は毎回呼ぶ
def aseq_twice_pos(a, b, s)
  e = a.step(b, s)
  e.filter_map do |x|
    y = e.next
    x + y if x > 0
  end
end

# Range の step で作る列でも同じ
def range_step_sq(a, b, s)
  e = (a..b).step(s)
  e.map { |x| x * e.next }
end

p aseq_sq(-3, 7, 2)
p aseq_sq(5, 1, 1)
p aseq_sq(10, -2, -3)
p aseq_pos_by_next(-4, 6, 3)
p aseq_nonpos_by_next(-4, 6, 3)
p aseq_twice_pos(-2, 9, 2)
p range_step_sq(1, 10, 4)
