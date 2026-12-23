# ブロックつきの sort をまとめるメソッド（docs/decisions/2026-12-22-sort-enumerator-rest.md）
def by_last_digit(xs)
  xs.sort { |a, b| a % 10 <=> b % 10 }
end

p by_last_digit([31, 12, 23, 9, 40])
xs = [15, 4, 28]
p by_last_digit(xs)
p xs
