# 終わりが 2^63 - 1 の Range を Struct#values_at に渡す（docs/decisions/2026-12-28-string-symbol-rest.md）
# known-diff: spinel-values-at-max-range
# CRuby は長さの計算が桁あふれして []。Spinel は始まりが小さいと IndexError
Tri = Struct.new(:a, :b, :c)
MAX = 9223372036854775807

def picked
  p yield
rescue IndexError => e
  puts "#{e.class}: #{e.message}"
end

t = Tri.new(10, 20, 30)
picked { t.values_at(0..MAX) }
picked { t.values_at(2..MAX) }
picked { t.values_at(MAX - 1..MAX) }
picked { t.values_at(MAX..MAX) }
picked { t.values_at(1..2) }
picked { t.values_at(2..4) }
