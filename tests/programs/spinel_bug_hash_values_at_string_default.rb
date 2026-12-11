# spinel-bug: reports/2026-12-12-hash-values-at-string-default.md
# 既定値のある Hash の values_at は、ないキーに既定値を返す。Spinel はキーが String の Hash だけ nil を返す
# （Symbol・Integer のキーと、h["z"]・dig は既定値を返す）
h = Hash.new(2)
h["x"] = 1
p h.values_at("x", "z")
p h["z"]
