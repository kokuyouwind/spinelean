# 凍結した Hash（docs/decisions/2026-12-22-freeze.md）。凍結は浅いので、値の配列は書き換えられる
h = {a: 1, "b" => [1]}.freeze
p h.frozen?, h[:a], h.fetch("b"), h.size, h.keys, h
begin; h[:c] = 1; rescue FrozenError => e; puts e.message; end
begin; h.delete(:zz); rescue => e; puts e.class, e.message; end
begin; h.merge!({}); rescue => e; puts e.message; end
begin; h.transform_values! { |v| puts "x"; v }; rescue => e; puts e.message; end
begin; h.select! { |k, v| puts "x"; true }; rescue => e; puts e.message; end
begin; h.delete_if { |k, v| puts "x"; true }; rescue => e; puts e.message; end
h["b"] << 2
p h, h.merge({c: 3}), h.map { |k, v| k }, h == {a: 1, "b" => [1, 2]}
h.each { |k, v| puts k; begin; h[:q] = 1; rescue => e; puts e.message; end }
p h.select { |k, v| v == 1 }, h.to_a, h.sum { |k, v| 1 }
g = h.merge({}); g[:z] = 1; p g.frozen?, g.size, h.frozen?
