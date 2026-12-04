# 段階86: 終わりのない列の take(n)・find・take_while と、chunk のブロックが例外を起こす形（docs/decisions/2026-12-05-endless-take-chunk-raise.md）
# 例外の前に閉じた区切りをブロックに渡すかどうかは CRuby と Spinel で違う（reports/2026-12-04-slice-when-eager-raise.md）ので、
# chunk のブロックで例外を起こすのは、ブロックの値を捨てる map だけにする

# 終わりのない列のはじめの k 個
def take_k(a, s, k)
  a.step(nil, s).take(k)
end

# a から数えて m で割り切れる最初の数
def next_multiple(a, m)
  a.step(nil, 1).find { |x| x % m == 0 }
end

# a から s ずつ進めて lim より小さいあいだ
def below(a, s, lim)
  a.step(nil, s).take_while { |x| x < lim }
end

# 偶奇の区切りの長さ。負の数があれば ArgumentError
def chunk_sizes(xs)
  xs.chunk { |x|
    raise ArgumentError, "negative" if x < 0
    x.even?
  }.map { |_k, v| v.size }
end

p take_k(3, 2, 4)
p take_k(5, -1, 1)
p take_k(0, 7, 3)
p next_multiple(7, 5)
p next_multiple(-7, 3)
p next_multiple(10, 10)
p below(1, 3, 20)
p below(-10, 4, 3)
p below(5, 1, 5)
p chunk_sizes([2, 4, 1, 3, 6])
begin
  p chunk_sizes([2, 4, 1, -3, 5])
rescue ArgumentError => e
  puts "error: #{e.message}"
end
p 1.step(nil, 2).take(3)
p 3.step.find { |x| x * x > 50 }
