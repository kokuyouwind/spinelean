# バイト列の String に1バイトずつ書き写す（docs/decisions/2026-12-24-byte-literals.md）。書き写している途中は、文字の途中で切れた
# UTF-8 でないバイト列になる。
# 定理は lean/SpinelSem/Specs/ByteRebuild.lean（どんな文字列も、書き写して UTF-8 に戻すと元の文字列になる）。
def rebuild(s)
  out = "".b
  s.each_byte { |b| out << b }
  out.force_encoding("UTF-8")
end

puts rebuild("héllo日本")
p rebuild("")
p rebuild("abc") == "abc"
p rebuild("日本語").bytesize
