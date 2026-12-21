# spinel-bug: reports/2026-12-07-enumerator-size-snapshot.md
# （新しい Spinel はコンパイルできるようになったが、配列に push したあとの `xs.each.map` の size を作った時点の 5 で返す。CRuby は 6）
# Enumerator を受け手にした、ブロックなしの Enumerable の呼び出しのうち、Spinel がコンパイルを断る形を含むもの
# docs/decisions/2026-12-07-enumerator-chain.md 
xs = [1, 2, 3, 4, 5]
p xs.each_slice(2).map.to_a
p xs.each_with_index.each_slice(2).to_a
p xs.each.reject.to_a
p 3.times.map.size
p xs.each.select.size
e = xs.each.map
xs.push(6)
p e.size, e.to_a
