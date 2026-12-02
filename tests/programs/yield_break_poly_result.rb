# spinel-bug: reports/2026-12-02-yield-break-poly-result.md
# 段階36: ブロックに値つきの break があるメソッド呼び出しの結果を、同じメソッドの別の呼び出し（yield の値を p に渡すメソッド）に
# 渡して変数に入れると、Spinel の生成した C がコンパイルできない（Integer の変数に RbVal を入れる）。
# CRuby と Lean の両モードは -4、-4、-4 を出して正常終了する。
def y0(a)
  p(yield(a))
end
x = y0(3) { |y| break 7 if y > 100; -4 }
z = y0(x) { |y| x }
