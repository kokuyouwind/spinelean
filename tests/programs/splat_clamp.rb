# 配列を `*` で引数に並べる呼び出しの仕様（docs/decisions/2026-12-23-splat-arguments.md）
def clamp(x, lo, hi) = x < lo ? lo : x > hi ? hi : x

def clamp_in(x, limits) = clamp(x, *limits)

p clamp_in(15, [0, 10])
p clamp_in(-3, [0, 10])
p clamp_in(7, [0, 10])
