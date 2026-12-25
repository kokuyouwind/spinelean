# `Fiber[:k] ||= v` だけを使うファイル（docs/decisions/2026-12-25-fiber-control.md）
# spinel-refuses: `Fiber[:k] ||= v` は Spinel がコンパイルしない（unsupported index-or/and-write）
f = Fiber.new do
  Fiber[:a] ||= 1
  Fiber[:a] += 2
end
p f.resume
