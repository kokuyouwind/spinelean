# spinel-bug: reports/2026-12-01-puts-recursive-array.md
# 自分を含む配列を puts すると、Spinel は1段深く出してから [...] を出す（CRuby は表示の途中の配列がまた出てきたら [...]）
b = [1]
b.push(b)
puts b
c = [1, [2]]
c[1].push(c)
puts c
