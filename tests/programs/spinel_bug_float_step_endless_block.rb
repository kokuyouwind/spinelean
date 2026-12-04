# spinel-bug: reports/2026-12-04-float-step-endless-block.md
# 段階84: Float が絡む終わりのない step にブロックを渡すと、Spinel は TypeError か、ブロックを呼ばずに受け手を返す
p(1.0.step { |x| break x if x > 2 })
p(1.step(nil, 0.5) { |x| break x if x > 2 })
