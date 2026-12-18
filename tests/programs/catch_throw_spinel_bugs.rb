# catch のブロックの break（docs/decisions/2026-12-18-catch-throw-method.md）。CRuby は catch を抜けて break の値を返すが、
# Spinel は LocalJumpError（break from proc-closure）になる
# spinel-bug: reports/2026-12-18-catch-block-break.md
p(catch(:b) { break 4 })
p(catch(:b) do
  [1, 2, 3].each { |i| break if i == 2 }
  break :out
end)
