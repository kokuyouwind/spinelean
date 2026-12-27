# 料金の定数を名前で引く。名前は String でも Symbol でもよい（docs/decisions/2026-12-27-constant-lookups.md）
module Rates
  BASE = 100
  GIFT = 250
end

def rate(name) = Rates.const_get(name)

def quote(name, count) = [rate(name), count]

p quote("GIFT", 2)
p quote(:BASE, 3)
