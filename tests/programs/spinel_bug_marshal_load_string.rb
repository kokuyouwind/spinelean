# spinel-bug: reports/2026-12-19-marshal-load-string.md
# Marshal.load で読んだ String は書き換えられ、同じオブジェクトを指す `@` は同じ String になる（CRuby）。
# Spinel では書き換えが効かず、`@` で指した2つも別の String になる。
x = Marshal.load(Marshal.dump(["abc", "de"]))
x[0] << "d"
p x
y = Marshal.load("\x04\b[\aI\"\x06x\x06:\x06ET@\x06")
y[0] << "y"
p y
