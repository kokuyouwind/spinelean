# キーワード引数を持つ lambda の仕様（docs/decisions/2026-12-24-proc-keywords.md）
# 値段から、ふつうの割引（10%）と、percent% の割引を引いた額
def quote(price, percent)
  cut = ->(base, rate: 10) { base * rate / 100 }
  price - cut.call(price) - cut.call(price, rate: percent)
end

p quote(500, 20)
p quote(1999, 5)
