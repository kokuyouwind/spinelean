# fetch_values と ENV.fetch の KeyError の key（docs/decisions/2026-12-25-misfit-calls.md）
def missing_key
  p yield
rescue KeyError => e
  p e.message, e.key
end

h = { 1 => :one, 3 => :three }
missing_key { h.fetch_values(1, 3) }
missing_key { h.fetch_values(1, 5, 7) }
missing_key { h.fetch(2) }
missing_key { ENV.fetch("SPINELEAN_NOT_SET") }
