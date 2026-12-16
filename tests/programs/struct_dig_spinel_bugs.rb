# Struct の dig で途中が nil のとき（意味論は CRuby に合わせる。docs/decisions/2026-12-16-struct-regexp-string-rest.md）
# spinel-bug: reports/2026-12-16-struct-dig-nil.md
S = Struct.new(:a, :b)
p S.new(nil, 3).dig(:a, :b)
