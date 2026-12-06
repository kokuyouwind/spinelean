# spinel-bug: reports/2026-12-03-enumerator-next-live-array.md
# 段階117: 配列の reverse_each の Enumerator の next（docs/decisions/2026-12-06-reverse-each-next.md）
# CRuby の Fiber の中の rb_ary_reverse_each は添字を持ち続け、再開のたびにいまの長さを読み直す（短くなっていたら新しい終わりから続ける）。
# Spinel は Enumerator を作ったときの配列を回す

# 後ろから1つ読み、配列の末尾を2つ取り除いてから、もう1つ読む
def read_after_pop(xs)
  e = xs.reverse_each
  a = e.next
  xs.pop
  xs.pop
  b = e.next
  [a, b]
end

p read_after_pop([1, 2, 3, 4, 5])
p read_after_pop([7, 8, 9])
