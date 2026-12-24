# `Fiber[:k] ||= v` だけを使うファイル（docs/decisions/2026-12-25-fiber-control.md）
p Fiber.new { Fiber[:a] ||= 1 }.resume
