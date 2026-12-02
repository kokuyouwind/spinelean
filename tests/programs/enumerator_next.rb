# 段階51: Enumerator の外部イテレータ（next・peek・rewind）と Kernel#loop
# 2つの並びを、小さいほうから1つずつ取り出して合わせる（マージ）
def merge(xs, ys)
  a = xs.each
  b = ys.each
  out = []
  loop do
    if b.peek < a.peek
      out << b.next
    else
      out << a.next
    end
  end
  # どちらかが終わったら、残りをそのまま足す
  loop do
    out << a.next
  end
  loop do
    out << b.next
  end
  out
end

p merge([1, 4, 9], [2, 3, 10, 11])
p merge([], [5, 6])

# 添字つきの Enumerator と、途中で止めて rewind
e = %w[red green blue].each.with_index(1)
p e.next
p e.next
p e.rewind.next

# Integer#times・upto・String#each_char の Enumerator
t = 3.times
total = 0
loop do
  total += t.next * 10
end
p total
s = "BalasRuby".each_char
first = ""
loop do
  c = s.next
  break if c == "R"
  first += c
end
puts first

# loop の値は break の値。ブロックの中の変数は回るたびに新しい
k = 0
found = loop do
  k += 1
  sq ||= k * k
  break sq if sq > 20
end
p found

# 最後まで回ると StopIteration
z = [7].each
p z.next
begin
  z.next
rescue StopIteration => ex
  puts ex.message
end
