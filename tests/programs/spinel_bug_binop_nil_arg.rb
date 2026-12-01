# spinel-bug: reports/2026-12-01-binop-nil-arg-checked-first.md
# nil に % を送ると、Ruby は受け手を先に見て NoMethodError（CRuby も Lean の両モードもそう）。
# 右辺も nil のとき、Spinel は右辺を Integer に直すほうを先に評価して TypeError を出す
# （sp_imod(sp_oint_val(x, "%"), sp_oint_arg(x)) の引数の評価順は C では未規定）。
def f(c)
  x = nil
  x = 5 if c
  x % x
end

puts f(true)
puts f(false)
