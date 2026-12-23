# Spinel の Set が CRuby と違うところ（docs/decisions/2026-12-23-set-hash-rest.md）
# spinel-bug: reports/2026-12-23-frozen-set-flatten-bang.md
# spinel-bug: reports/2026-12-23-set-to-set-map-bang.md
s = Set[1, 2].freeze
p s.flatten!
x = Set.new([1, 2, nil]).compare_by_identity
p x.to_set.equal?(x)
x.map! { |v| v == 5 ? 1 : v }
