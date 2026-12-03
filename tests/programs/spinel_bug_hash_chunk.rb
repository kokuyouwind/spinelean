# spinel-bug: reports/2026-12-03-hash-chunk-missing.md
# Hash の chunk（Enumerable#chunk）が NoMethodError になる。CRuby は [キー, 値] の組を順に渡して区切る
h = { "a" => 1, "b" => 1, "c" => 2 }
h.chunk { |k, v| v }.each { |v, pairs| puts "#{v} #{pairs.map { |k, _| k }.join}" }
