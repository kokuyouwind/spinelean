# spinel-bug: reports/2026-12-02-block-param-never-yielded.md
# 段階37: メソッドが受け取るブロックを一度も呼ばない（yield も b.call もしない）とき、ブロックの引数の型が決まらず（RbVal）、
# その引数を m1(整数, y) のように、ほかの場所で Integer で呼ばれているメソッドに渡すと、Spinel の生成した C がコンパイルできない。
# CRuby と Lean の両モードは 1 を出して正常終了する。
def m0(&b)
  1
end

def m1(a, b)
  b - a
end

m0 { |y| m1(1, y) }
puts m1(3, 4)
