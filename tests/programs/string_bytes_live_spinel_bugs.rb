# ブロックの中で受け手を書き換える each_byte・bytes・each_codepoint・codepoints（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-12-str-each-byte-snapshot.md
# CRuby は毎回いまの長さと中身を読むので、足した文字も渡す。Spinel は呼んだときの中身だけを渡す
# （docs/decisions/2026-12-12-string-blocks.md）
x = +"abc"
x.each_byte { |b| x << "d" if x.size < 5; p b }
x = +"ab"
p(x.codepoints { |c| x << "z" if x.size < 4; p c })
x = +"ab"
p(x.each_byte { |b| x.replace(""); p b })
