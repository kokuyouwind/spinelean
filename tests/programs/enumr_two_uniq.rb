# spinel-refuses: 値を2つ渡す Enumerator の uniq を Spinel が断る
# each_with_index・Range の each_with_index の Enumerator の uniq は、要素と添字の2つの値を分けてブロックに渡し、
# キーがはじめて出た位置の組 [要素, 添字] を残す（docs/decisions/2026-12-08-enumerator-two-uniq.md）

# 3 で割った余りが違う要素の数（ブロックは要素と添字を受ける）
def ewi_uniq_mod(xs)
  xs.each_with_index.uniq { |x, i| x % 3 }.size
end

# 違う要素の数（ブロックは要素だけを受ける）
def ewi_uniq_first(xs)
  xs.each_with_index.uniq { |x| x }.size
end

# lo..up のうち 3 で割った余りが違うものの数
def range_ewi_uniq(lo, up)
  (lo..up).each_with_index.uniq { |x, i| x % 3 }.size
end

puts ewi_uniq_mod([4, 7, 5, 2, 9])
puts ewi_uniq_mod([])
puts ewi_uniq_first([3, 1, 3, 3, 1])
p [5, 5, 7].each_with_index.uniq { |x, i| x }
p [5, 6, 7].each_with_index.uniq { |x, i| i % 2 }
puts range_ewi_uniq(3, 9)
puts range_ewi_uniq(4, 4)
