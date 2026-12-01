# spinel-bug: reports/2026-12-01-blockless-yield-untyped.md
# ブロックなしでしか呼ばないメソッドの yield の値は、Spinel では型が決まらない（sp_RbVal のまま）。
# その値を Integer として使うと、通らない枝にあっても生成した C がコンパイルできない。
# CRuby と Lean の両モードは 5 を出して正常終了する（yield の枝は通らない）。
def pick(x)
  if x == 1
    yield(x)
  else
    5
  end
end

def scaled(x)
  if x == 1
    10 / yield(x)
  else
    x
  end
end

puts pick(3)
puts scaled(4)
