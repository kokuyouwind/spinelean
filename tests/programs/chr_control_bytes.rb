# 制御文字の chr を、エンコーディングの違いが見えないところで使う（docs/decisions/2026-12-24-value-ops.md）
p 0.chr.length, 127.chr.bytes, 1.chr.ord, (0.chr * 3).size
s = "a" + 0.chr + "b"
p s, s.size, "x#{7.chr}y"
b = +"head"
b << 1.chr << 65.chr
p b, b.bytes
nul = 0.chr
p "k#{nul}v".split(nul == "\0" ? "\0" : "")
