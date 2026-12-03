# spinel-bug: reports/2026-12-03-chunk-special-keys.md
# 段階70: chunk のブロックが nil・Symbol・:_alone・:_separator を返す場合（.to_a をすぐにつけない形）
# 0 で区切った、0 でない数の続きの長さ（キーが nil の 0 は捨てる）
def nonzero_sizes(xs)
  xs.chunk { |x| x == 0 ? nil : true }.map { |_k, v| v.size }
end

# 偶奇を Symbol のキーにした区切りのキー
def parity_keys(xs)
  xs.chunk { |x| x.even? ? :even : :odd }.map { |k, _v| k }
end

# 0 はそれだけの区切り（:_alone）にして、ほかは符号で区切った長さ
def alone_sizes(xs)
  xs.chunk { |x| x == 0 ? :_alone : x > 0 }.map { |_k, v| v.size }
end

p nonzero_sizes([1, 2, 0, 3, 0, 0, 4])
p nonzero_sizes([0, 0])
p parity_keys([1, 3, 2, 4, 5])
p alone_sizes([1, 2, 0, 0, 3, -1])
p [1, -2, 3, 4, -5, 6].chunk { |x| x < 0 ? :_separator : x.even? }.to_a
