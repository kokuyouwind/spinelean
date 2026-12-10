# spinel-bug: reports/2026-12-11-array-sum-block-grow.md
# 配列の sum { ... } も毎回いまの長さを読み直すので、ブロックが足した要素も足し合わせる（CRuby の ary_sum もいまの長さを読む）。
# 固定版の Spinel は始めたときの長さまでしか回らない（docs/decisions/2026-12-11-array-iter-grow.md）。
xs = [1]
p xs.sum { |x| xs << x if xs.size < 4; 1 }
p xs
ys = [2, 3]
p ys.sum(10) { |y| ys << y + 1 if ys.size < 4; y }
p ys
