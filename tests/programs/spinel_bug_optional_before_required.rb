# spinel-bug: reports/2027-01-01-block-optional-before-required.md
# ブロックの、既定値のある引数の後ろの必須の引数（docs/decisions/2027-01-01-argument-rest-stops.md）
[[1, 2, 3]].each { |a = 8, b| p [a, b] }
