# `Hash.new` に渡す `*args` と `**opts`（docs/decisions/2026-12-24-own-method-keywords.md）
def table(*args, **opts) = Hash.new(*args, **opts)
p table(3, capacity: 5)[:a], table(capacity: 5)[:a], table(4)[:a]
begin
  table(1, capacity: 1, j: 2)
rescue ArgumentError => err
  puts err.message
end
