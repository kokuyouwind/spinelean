# spinel-bug: reports/2026-12-03-enumerator-next-live-array.md
# 段階117: 配列の reverse_each の Enumerator の next は、CRuby では Fiber の中の rb_ary_reverse_each が添字を持ち続け、
# 再開のたびにいまの長さを読み直す（短くなっていたら新しい終わりから続ける）。Spinel は作ったときの配列を回す
a = [1, 2, 3]
e = a.reverse_each
p e.next
a << 9
p e.next
p e.peek
a.pop
a.pop
p e.next
begin
  e.next
rescue StopIteration => ex
  p ex.result
end
e.rewind
p e.next
b = [1, 2, 3, 4, 5]
f = b.reverse_each
p f.next
b.pop
b.pop
b.pop
p f.next
b[0] = 7
p f.next
