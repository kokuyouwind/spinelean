# Hash の select!・filter!・keep_if・reject!・delete_if と Integer#[] の2引数・Range。
# docs/decisions/2026-12-12-hash-bang-dig.md

# 在庫が 0 の品を消す。何も消さなければ nil
def drop_sold_out(stock)
  stock.reject! { |name, n| n == 0 }
end

# 予算以内の品だけを残す
def within_budget(prices, budget)
  prices.keep_if { |name, price| price <= budget }
end

stock = { apple: 3, banana: 0, cherry: 5, date: 0 }
p drop_sold_out(stock), stock
p drop_sold_out(stock)
prices = { pen: 120, book: 980, eraser: 80 }
p within_budget(prices, 500), prices
p prices.select! { |name, price| price > 100 }, prices
p prices.filter! { |name, price| price > 100 }

# ブロックの中からは、それまでに消した組は消えて見える
seen = []
h = { a: 1, b: 2, c: 3 }
h.delete_if { |k, v| seen << h.size; v.odd? }
p h, seen

# break で抜けても、それまでに消した組は消えたまま
h = { a: 1, b: 2, c: 3 }
p h.delete_if { |k, v| break k if v == 2; true }, h

# 新しいキーは足せない
begin
  h.keep_if { |k, v| h[:z] = 0 }
rescue RuntimeError => e
  puts e.message
end

# Integer#[] でビットを切り出す（0b111000）
n = 56
p n[3, 3], n[3..5], n[3...5], n[4..], n[5..2]
