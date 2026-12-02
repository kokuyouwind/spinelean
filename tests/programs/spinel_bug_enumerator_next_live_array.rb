# spinel-bug: reports/2026-12-03-enumerator-next-live-array.md
# Array#each の Enumerator の next は、そのときの配列の次の要素を返すはずが、Spinel は Enumerator を作ったときの要素を返す
a = [1, 2, 3]
e = a.each
p e.next
a[1] = 20
a.push(4)
p e.next
p e.next
p e.next
