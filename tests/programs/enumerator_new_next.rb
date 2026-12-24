# Enumerator.new の Enumerator を next・peek・rewind で回す。何度回しても同じ値を渡す本体だけを読む
# （docs/decisions/2026-12-24-enumerator-new.md）
def evens(from)
  Enumerator.new do |y|
    n = from
    loop do
      y << n if n.even?
      n += 1
    end
  end
end
e = evens(3)
p e.next, e.next, e.peek, e.next
e.rewind
p e.next

short = Enumerator.new do |y|
  y << :a
  y.yield([1, 2])
  :finished
end
p short.next, short.next
begin
  short.next
rescue StopIteration => err
  puts err.message
  p err.result
end

# 2つの列を、小さい順に混ぜる
def merge(xs, ys)
  a = Enumerator.new { |y| xs.each { |v| y << v } }
  b = Enumerator.new { |y| ys.each { |v| y << v } }
  out = []
  loop { out << (a.peek <= b.peek ? a.next : b.next) }
  out
end
p merge([1, 4, 6], [2, 3, 9])
