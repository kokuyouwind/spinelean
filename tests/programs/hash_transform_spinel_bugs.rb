# Hash の transform_keys・transform_keys!・transform_values! で CRuby と Spinel が違う形（意味論は CRuby に合わせる。
# docs/decisions/2026-12-13-hash-enum-methods.md）
# spinel-bug: reports/2026-12-13-hash-transform-keys-symbol-id.md
# spinel-bug: reports/2026-12-13-hash-transform-keys-bang-order.md
# spinel-bug: reports/2026-12-13-hash-transform-values-bang-break.md
p({ a: 1, b: 2 }.transform_keys { |k| 7 })
h = { 3 => :a, 5 => :b, 4 => :c }
p(h.transform_keys! { |k| k - 1 })
g = { a: 1, b: 2 }
p(g.transform_values! { |v| break 0 if v > 1; v + 10 })
p g
