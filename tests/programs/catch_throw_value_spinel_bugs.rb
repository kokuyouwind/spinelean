# 値を使う位置の throw（docs/decisions/2026-12-18-catch-throw-method.md）。Spinel は throw の値を使う式（条件演算子の枝）の
# C をコンパイルできない（void value not ignored）
# spinel-bug: reports/2026-12-18-throw-as-value.md
sum = catch(:stop) do
  (1..10).inject(0) { |s, i| s + i > 20 ? throw(:stop, s) : s + i }
end
p sum
