# キーワード引数を使うメソッドの仕様（docs/decisions/2026-12-23-source-rewrite.md）
def price(unit, qty: 1, off: 0)
  total = unit * qty
  if off > total
    0
  else
    total - off
  end
end

puts price(120)
puts price(120, qty: 3)
puts price(120, off: 50, qty: 2)
puts price(10, off: 30)
