# spinel-bug: reports/2026-12-02-opassign-promoted-index.md
# 段階36: while の中で増える Integer（Bignum に昇格する変数）に `x *= a[0]`（配列の要素を op-assign）すると、
# Spinel の生成した C がコンパイルできない（sp_bigint_mul の第2引数に int を渡す）。`x = x * a[0]` は通る。
# CRuby は 29710560901343952451059843069 を出す。
x = 3
a = [2147483647, 5]
w = 3
while w > 0
  w -= 1
  x *= a[0]
end
puts x
