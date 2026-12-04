# spinel-bug: reports/2026-12-04-step-float-inf-limit.md
# 段階84: 終わりが幅の向きの Float の無限大で、受け手と幅が Integer なら、CRuby は Integer を渡す（Spinel は Float）
p 1.step(1.0 / 0, 2) { |x| break x if x > 4 }
p(3.step(-1.0 / 0, -1) { |x| break x if x < 0 })
