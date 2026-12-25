# トップレベルの @x を書き換えるメソッドの仕様の題材。仕様の証明は lean/SpinelSem/Specs/DepositTotal.lean
@total = 100

def deposit(n)
  @total += n
end

p deposit(30)
self.deposit(-50)
p @total
