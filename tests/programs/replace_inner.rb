# 配列の両端を残して、間を別の配列の要素に置き換える
# （docs/decisions/2026-12-24-out-of-model.md。仕様は lean/SpinelSem/Specs/ReplaceInner.lean）
def replace_inner(xs, ys)
  xs[1...-1] = ys
  xs
end

p replace_inner([1, 2, 3, 4], [9])
p replace_inner([1, 2], [7, 8, 9])
p replace_inner([:first, 0, :last], [])

row = ["|", 0, "|"]
replace_inner(row, [1, 2])
p row
row = [1, 2, 3]
p replace_inner(row, row)
