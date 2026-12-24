# int64 に収まらない総量を等分する。0 で割ったときは rescue で受け止めて 0 にする
SUPPLY = 18446744073709551616

def share(total, holders)
  total / holders
rescue ZeroDivisionError
  0
end

p share(SUPPLY, 4)
p share(SUPPLY, 0)
p share(-7, 2)
p share(SUPPLY, 3)
