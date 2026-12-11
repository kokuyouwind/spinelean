# spinel-bug: reports/2026-12-12-hash-update-empty-literal-arg.md
# update に Hash を2つ以上渡し、その中に空の Hash リテラル {} があると、Spinel は実行時に NoMethodError で止まる
# （merge と merge! は同じ引数で動く。{} を変数に入れてから渡しても動く）
g = { a: 1 }
p g.update({ b: 2 }, {})
p g
