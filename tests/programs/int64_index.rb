# 添字が 64 ビットに収まるかの境界（docs/decisions/2026-12-24-boundary-ints.md）。64 ビットに収まらない添字は、
# nil ではなく RangeError になる。
def pick(xs, i)
  xs[i]
end

def letter(s, i)
  s[i]
end

xs = [10, 20, 30]
p pick(xs, 2)
p pick(xs, -3)
p pick(xs, 3)
p pick(xs, 9223372036854775807)
p pick(xs, -9223372036854775807 - 1)
p letter("abc", 1)
p letter("abc", 9223372036854775807)
