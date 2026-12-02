# 段階48: 連続する番号をまとめて「1-3,5,7-8」の形にする（chunk_while と、配列を分解して受け取るブロック）
def ranges(xs)
  xs.chunk_while { |a, b| b == a + 1 }.to_a.map { |c| [c.first, c.last] }
end

def show(xs)
  ranges(xs).map { |a, b| a == b ? a.to_s : "#{a}-#{b}" }.join(",")
end

puts show([1, 2, 3, 5, 7, 8])
puts show([4])
p ranges([10, 11, 13])
words = %w[pear fig apple]
p words.minmax
puts words.sort.join(" ")
