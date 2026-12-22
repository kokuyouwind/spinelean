# CRuby が正規化のライブラリを読み込むときに応答するかを尋ねる名前（load_iseq・translate）を、トップレベルに定義しても結果は変わらない
# （docs/decisions/2026-12-22-unicode-normalize.md）
def translate(x)
  puts "translate"
  x
end

def load_iseq(x)
  puts "load_iseq"
  x
end

puts "é".unicode_normalize(:nfd).length
puts translate(1) + load_iseq(2)
