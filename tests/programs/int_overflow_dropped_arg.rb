# known-diff: spinel-int64-overflow
# lean-out-of-model: spinel
# Spinel は、使わない引数（見つかったときの fetch の既定値、空の配列リテラルの count の引数）を計算しないので、その桁あふれは起きない。
# 意味論は Spinel モードで対象外にする
big = 4611686018427387904
p({ a: 1 }.fetch(:a, 7 + 1))
p [5].fetch(3, big - 1)
p({ a: 1 }.fetch(:a, big * 2))
p [5].fetch(0, big + big)
p [].count(big * 2)
x = big * 2
p x
