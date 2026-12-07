# spinel-bug: reports/2026-12-07-for-empty-array-literal.md
# 空の配列リテラルを回す for の値を使うと、Spinel の生成した C がコンパイルできない（CRuby は [] を表示する）
x = for z in [] do end
p x
