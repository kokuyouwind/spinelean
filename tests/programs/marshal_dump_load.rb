# Marshal.dump と Marshal.load（docs/decisions/2026-12-19-marshal.md）

# バイトが決まる値（ASCII だけの String を含まないもの）の dump
p Marshal.dump(nil)
p Marshal.dump([true, false])
p Marshal.dump([0, 1, 122, 123, -1, -123, -124, 255, 256, 65535, 65536, 2**30 - 1, -(2**30)])
p Marshal.dump([2**30, -(2**30) - 1, 2**62 - 1, 2**62, -(2**64)])
p Marshal.dump([1.5, -0.0, 0.1, 100.0, 1.5e-7, 1e100])
p Marshal.dump(["é", :ab, :ab, :c])
p Marshal.dump({ 1 => [2], 3 => nil })
h = Hash.new(5)
h[:k] = 1
p Marshal.dump(h)
p Marshal.dump([1..3, 1...3])
p Marshal.dump(1.5..)
a = [7]
p Marshal.dump([a, a, [a]])
c = [1]
c << c
p Marshal.dump(c)
p Marshal.dump(Marshal.dump(1))
d = Marshal.dump([1, 2])
p d.bytesize
p d == Marshal.dump([1, 2])
p d == Marshal.dump([1, 3])
p d.is_a?(String)

# 読み戻し
p Marshal.load(Marshal.dump([1, "x", :y, nil, true, [2, 3], { a: 1 }, 2.5, 2**70, 1..4]))
x = Marshal.load(Marshal.dump(["abc", "dé"]))
p x[0]
p x[1] == "dé"
p x[1].size
y = Marshal.load(Marshal.dump([a, a]))
y[0] << 8
p y
p a
z = Marshal.load(Marshal.dump(c))
p z[1][1][0]
z[1] << 2
p z.size
g = Marshal.load(Marshal.dump(h))
p g[:zz]
p Marshal.load("\x04\bi\x06")
p Marshal.load("\x04\b[\aI\"\x06x\x06:\x06ETf\b2.5")
s = +"q"
h2 = {}
h2[s] = [s]
p Marshal.load(Marshal.dump(h2))

