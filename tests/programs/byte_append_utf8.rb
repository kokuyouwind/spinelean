# UTF-8 の String に、append_as_bytes・setbyte・<< でバイトを足す（docs/decisions/2026-12-24-byte-literals.md）。足している途中は、
# 文字の途中で切れた UTF-8 でない String になる。
t = +"caf"
t.append_as_bytes(0xC3)
p t, t.valid_encoding?
t.append_as_bytes(0xA9)
p t, t.valid_encoding?
t.setbyte(0, 0x43)
p t

# 整数の `<<` は、UTF-8 の文字の番号
u = +"x"
u << 233 << 0x3042
p u, u.bytes
