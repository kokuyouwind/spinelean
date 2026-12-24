# ブロックに引数を渡さない loop の `|*xs|` は空の配列（docs/decisions/2026-12-24-fiber.md）
# spinel-bug: reports/2026-12-24-loop-rest-parameter.md
# Spinel は nil にする

f = Fiber.new { loop { |*xs| Fiber.yield xs; break } }
p f.resume
