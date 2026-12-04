# spinel-bug: reports/2026-12-04-step-by-only.md
# 段階84: Spinel は to: なしの step(by: s) を TypeError にする（to: と一緒なら動く）
p 1.step(by: 3).first(4)
r = 1.step(by: 2) { |i| break i * 10 if i > 6 }
p r
