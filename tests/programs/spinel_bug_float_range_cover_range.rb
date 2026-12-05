# spinel-bug: reports/2026-12-05-float-range-cover-range.md
# Float の Range の cover? に、まるごと入る Range を渡すと Spinel は false を返す（CRuby は true）。
p (1.0..2.0).cover?(1.0..1.5)
p (1.0..2.0).cover?(1..2)
p (1.0..2.0).cover?(1...3)
p (1.0...2.0).cover?(1.0...2.0)
