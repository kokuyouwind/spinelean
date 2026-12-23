# 文字列の encoding を調べて、UTF-8 ならそのまま、ほかなら名前をつけて表示する（docs/decisions/2026-12-23-string-encoding.md）
# 仕様は lean/SpinelSem/Specs/Utf8Label.lean

# 表示する文字列。s が UTF-8 なら s そのもの
def label(s)
  if s.encoding == Encoding::UTF_8
    s
  else
    "[" + s.encoding.name + "]"
  end
end

puts label("hello")
puts label("")
puts label("日本語")
puts label("caf\u00e9" + "!")
