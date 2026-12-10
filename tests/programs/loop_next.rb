# loop do ... end の中で next を使う。1 から n までのうち偶数を next で飛ばし、奇数の個数を数える
# （docs/decisions/2026-12-11-loop-next.md）。

# 値を使わない位置の loop: break で抜けたあとに数えた c を返す
def odd_count(n)
  i = 0
  c = 0
  loop do
    i += 1
    break if i > n
    next if i % 2 == 0
    c += 1
  end
  c
end

# 値を使う位置の loop: break の値（数えた c）が loop の値になる
def odd_value(n)
  i = 0
  c = 0
  loop do
    i += 1
    break c if i > n
    next if i % 2 == 0
    c += 1
  end
end

p odd_count(0), odd_count(1), odd_count(6), odd_count(7)
p odd_value(0), odd_value(1), odd_value(10), odd_value(11)
