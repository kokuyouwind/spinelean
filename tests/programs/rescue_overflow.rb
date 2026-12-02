# lean-out-of-model: spinel
# Spinel モードの Integer のあふれ（RangeError）を rescue したときは意味論の対象外（段階39）。
# CRuby では多倍長になるので rescue に入らない
def big(n)
  x = 1
  i = 0
  while i < n
    x = x * 1000
    i += 1
  end
  x
end

begin
  puts big(30) > 0
rescue RangeError => e
  puts e.message
end
