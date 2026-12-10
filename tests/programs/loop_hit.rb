# loop do ... end の中で値を進め、m に当たったら break で抜ける。当たれば当たるまでの回数を返し、
# 当たらなければ終わらない（docs/decisions/2026-12-11-loop-fuel.md）。ここでは当たる引数でだけ呼ぶ。

# a, a + d, a + 2d, ... と進め、m に当たったらそれまでの回数を返す（値を使わない位置の loop）
def loop_count(a, d, m)
  c = 0
  i = a
  loop do
    c += 1
    break if i == m
    i += d
  end
  c
end

# 同じく進め、m に当たったら break の値（それまでの回数）が loop の値になる（値を使う位置の loop）
def loop_value(a, d, m)
  c = 0
  i = a
  loop do
    c += 1
    break c if i == m
    i += d
  end
end

p loop_count(3, 1, 7), loop_count(-2, 5, -2), loop_count(10, -4, -6)
p loop_value(0, 3, 30), loop_value(5, 5, 5), loop_value(1, -1, -3)
