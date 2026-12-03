# spinel-bug: reports/2026-12-03-chunk-each-eager.md
# ブロックを覚えた chunk の Enumerator を each で回すと、CRuby は中のブロック（キーを求める）と外のブロックを交互に呼び、
# each の値は nil。Spinel は先に全部の区切りを作ってから外のブロックを呼び、each の値は区切りの配列になる。
seen = []
r = [1, 2, 3, 4, 5].chunk { |x| seen << x; x / 2 }.each { |k, v| seen << [k, v] }
p seen
p r
s = [1, 2, 4].slice_when { |a, b| b != a + 1 }.each { |v| seen << v }
p s
