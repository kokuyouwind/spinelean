# Marshal.load(Marshal.dump(x)) で配列を深く写す（docs/decisions/2026-12-19-marshal.md）
def deep_copy(xs)
  Marshal.load(Marshal.dump(xs))
end

a = [3, -1, 200, 70000]
b = deep_copy(a)
b << 5
p a
p b
p b == a + [5]
m = [[1, 2], [3]]
n = deep_copy(m)
n[0] << 9
p m
p n
