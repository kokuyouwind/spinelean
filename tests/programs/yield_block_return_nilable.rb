# spinel-bug: reports/2026-12-01-yield-block-return-nilable.md
# 段階17: yield の値が nil になりうる Integer（引数に nil も渡す）のメソッドに、return するブロックを渡すと、
# Spinel の生成した C がコンパイルできない（return の後のブロックの値の代わりに int の 0 を置くため）。
# CRuby と Lean の両モードは 4、0、1 を出して正常終了する。
def bump(x)
  v = yield(x)
  if v == nil
    0
  else
    v + 1
  end
end

def first(x)
  bump(x) { |y| return 1 }
end

puts bump(3) { |y| y }
puts bump(nil) { |y| y }
puts first(5)
