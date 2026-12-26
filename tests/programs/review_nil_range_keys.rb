# Hash のキーの nil..nil は、添字の全部を指す Range とは違う（docs/decisions/2026-12-25-range-values-more.md）
h = { (nil..nil) => 1 }
p h[nil..nil]
r = (:a..:b)
p r
