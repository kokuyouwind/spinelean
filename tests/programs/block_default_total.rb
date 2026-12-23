# 必須でない引数を持つブロックの仕様（docs/decisions/2026-12-24-proc-parameters.md）
# 商品ごとの [値段, 個数] の合計。個数を書かなければ1個
def total(items)
  sum = 0
  items.each { |price, count = 1| sum += price * count }
  sum
end

p total([[100, 2], [50], [30, 3]])
p total([[120]])
p total([])
