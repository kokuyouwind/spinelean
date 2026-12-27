# frozen_string_literal: false
# spinel-bug: reports/2026-12-28-unary-plus-unfrozen.md
# `frozen_string_literal: false` のリテラルは書き換えできるので、`+s` は s を返す
s = "bar"
u = +s
u << "x"
p s
c = "k".freeze
d = +c
d << "1"
p c, d
