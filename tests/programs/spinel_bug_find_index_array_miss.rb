# spinel-bug: reports/2026-12-03-find-index-array-miss.md
# 配列を値に渡した find_index は、見つからなければ nil（CRuby の rb_equal で比べる）。
# Spinel は見つからないと TypeError（no implicit conversion from nil to integer）になる。
h = {1 => "a", 2 => "b"}
p h.find_index([2, "b"])
x = h.find_index([2, "c"])
p x
