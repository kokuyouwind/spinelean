# spinel-bug: reports/2026-12-27-integer-sqrt-type-error.md
# Integer.sqrt に数でない値を渡したときの例外の文（docs/decisions/2026-12-27-core-calls.md）
["9", nil, :a].each do |x|
  Integer.sqrt(x)
rescue TypeError => e
  puts e.message
end
