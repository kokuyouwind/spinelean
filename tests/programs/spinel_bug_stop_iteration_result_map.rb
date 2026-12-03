# spinel-bug: reports/2026-12-03-stop-iteration-result-map.md
# map・select の Enumerator を next で最後まで回した StopIteration の result は、ブロックが nil を返したときの map・select の値
# （[nil, nil] と []）のはずが、Spinel は元の配列 [1, 2] を返す
e = [1, 2].map
r = loop { e.next }
p r
s = [1, 2].select
p(loop { s.next })
