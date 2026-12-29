# Marshal.dump のあるファイルでも、文字列リテラルの `+s` は写しを返す（写しを書き換えても s は変わらない）
s = "bar"
u = +s
u << "x"
p s, u
p Marshal.dump(1..2)
p Marshal.load(Marshal.dump([s, 1..2]))
