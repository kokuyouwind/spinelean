# 重さがわからないと、既定の単価を決めるところで断る送料の内訳（docs/decisions/2026-12-27-argument-forms.md）
def fee(kg, rate = (kg.nil? ? raise(ArgumentError, "no weight") : 120))
  [kg, rate]
end

def quote(kg)
  fee(kg)
rescue ArgumentError => e
  [e.message]
end

p quote(5)
p quote(nil)
p fee(40, 100)
p fee(nil, 100)
