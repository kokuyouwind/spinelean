# ブロックで受け手を書き換える String のブロックつきの呼び出しを、そのままメソッドの引数にした形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-12-str-each-byte-snapshot.md
# CRuby は書き換えた後の受け手を渡す。Spinel は呼んだときの中身を渡す（代入してから渡すと CRuby と同じ）
# （docs/decisions/2026-12-12-string-blocks.md）
x = +"abc"
p(x.each_char { |c| x << "q" if x.size < 5 })
x = +"abc"
p(x.chars { |c| x << "q" if x.size < 5 })
