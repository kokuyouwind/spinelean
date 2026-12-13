# 正規表現の =~ と $1 で書いたメソッドと、その仕様（docs/decisions/2026-12-13-regexp.md）

# `名前=値` の行の名前（そうでない行は nil）
def key_of(line)
  if line =~ /\A(\w+)=/
    $1
  end
end

p key_of("width=80")
p key_of("=80")
p key_of("no equal")
