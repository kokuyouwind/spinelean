# spinel-bug: reports/2026-12-02-nested-block-call-arg.md
# 段階36: `&b` を受け取るメソッドで、b.call の引数に b.call を含む式（p0 / b.call(p0)）を入れ、そのメソッドを2回呼ぶと、
# Spinel の生成した C がコンパイルできない（RbVal と int の型が合わない）。呼び出しが1回だけならコンパイルできる。
# CRuby と Lean の両モードは 1、7 を出して正常終了する。
def m0(p0, &b)
  b.call(p0 / b.call(p0))
end
puts m0(5) { |y| y + 1 }
puts m0(6) { |y| 7 }
