# 条件の中で定義し直すメソッド（docs/decisions/2026-12-24-dynamic-definitions.md）。`start_sale(true)` の後は、半額の定義が効く。
# 仕様は lean/SpinelSem/Specs/SalePrice.lean
def price(n) = n * 100

def start_sale(open)
  if open
    def price(n) = n * 50
  end
end

p price(3)
start_sale(false)
p price(3)
start_sale(true)
p price(3)
