# 段階117: 配列の reverse_each の Enumerator の next・peek・rewind（CRuby の Fiber の中の rb_ary_reverse_each）
# 配列を書き換えない形。書き換える形は spinel_bug_reverse_each_next_live_array.rb（Spinel は作ったときの配列を回す）
a = [10, 20, 30]
e = a.reverse_each
p e.next
p e.peek
p e.next
p e.next
begin
  e.next
rescue StopIteration => ex
  p ex.result
end
begin
  e.peek
rescue StopIteration
  puts "still done"
end
e.rewind
p e.next
p e.next
e.rewind
p e.peek
p e.next
z = [].reverse_each
begin
  z.next
rescue StopIteration => ex
  p ex.result
end
r = (1..4).reverse_each
p r.next
p r.next
s = 0
f = [3, 1, 4, 1, 5].reverse_each
loop do
  s = s * 10 + f.next
end
p s
