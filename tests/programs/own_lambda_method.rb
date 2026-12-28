# spinel-bug: reports/2026-12-28-own-lambda-method.md
# 自作の lambda は、文面のブロックをそのまま渡すとは限らない
def lambda(&b)
  ->(x) { false }
end
p [1, 2].each_with_index.select(&lambda { |x = 9| true })
