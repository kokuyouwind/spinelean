# Spinel が凍結したオブジェクトで CRuby と違うところ（docs/decisions/2026-12-22-freeze.md）
# spinel-bug: reports/2026-12-22-frozen-block-before-error.md
# spinel-bug: reports/2026-12-22-frozen-empty-string-tr.md
# spinel-bug: reports/2026-12-23-frozen-gsub-enumerator.md
def t; yield; rescue FrozenError => e; puts "#{e.class}: #{e.message}"; end
a = [3, 1, 2].freeze
t { a.sort! { |x, y| puts "block"; x <=> y } }
s = (+"abc").freeze
t { s.gsub!(/a/) { |m| puts "block"; m } }
e = (+"").freeze
t { p e.tr!("a", "b") }
t { p e.delete!("a") }
t { s.gsub!("a"); puts "none" }
