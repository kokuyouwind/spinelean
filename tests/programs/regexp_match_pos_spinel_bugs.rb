# spinel-bug: reports/2026-12-13-regexp-match-pos-past-end.md
# Regexp#match・String#match の pos が長さより後ろのとき、CRuby は長さに丸めて探す（末尾の空の当たり）。Spinel は nil
p(/b*/.match("ab", 5))
p "ab".match(/\z/, 3)
