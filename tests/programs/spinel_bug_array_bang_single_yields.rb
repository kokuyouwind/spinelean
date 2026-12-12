# spinel-bug: reports/2026-12-12-array-bang-single-yields.md
# 要素が1つの配列の sort_by! と uniq! に渡したブロックを、Spinel は呼ぶ（CRuby は長さが1以下ならブロックを呼ばない）
a = [3]
a.sort_by! { |x| puts "sort_by! called"; x }
p a
b = [3]
p b.uniq! { |x| puts "uniq! called"; x }
