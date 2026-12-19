# バイト列の String（docs/decisions/2026-12-19-byte-strings.md）: 文字列を n バイト以内に、文字の途中で切らずに縮める。
# byteslice は文字の途中で切ると壊れた UTF-8 の文字列を作るので、valid_encoding? が真になるまで1バイトずつ戻す。
# 定理は lean/SpinelSem/Specs/ByteTruncate.lean（いつも正しい UTF-8 の文字列を返し、それは元の文字列のバイトの先頭で、n バイト以内）。
def truncate_bytes(s, n)
  return s if s.bytesize <= n
  t = s.byteslice(0, n)
  until t.valid_encoding?
    n -= 1
    t = s.byteslice(0, n)
  end
  t
end

s = "héllo日本"
p truncate_bytes(s, 20)
p truncate_bytes(s, 12)
p truncate_bytes(s, 11)
p truncate_bytes(s, 9)
p truncate_bytes(s, 8)
p truncate_bytes(s, 2)
p truncate_bytes(s, 1)
p truncate_bytes(s, 0)
p truncate_bytes("abc", 2)
p truncate_bytes("日本語", 4).valid_encoding?
p s.byteslice(0, 8).valid_encoding?
p s.byteslice(0, 8)
p s.byteslice(0, 8).scrub("?")
