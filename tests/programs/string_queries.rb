# String と Symbol の問い合わせと新しい String を返すメソッド（strip・start_with?・rjust・capitalize・Symbol#name）。
# docs/decisions/2026-12-11-string-queries.md

# 前後の空白を取った行。# で始まればコメントとして nil
def clean(line)
  t = line.strip
  if t.start_with?("#")
    nil
  else
    t
  end
end

# 幅 w に 0 で右寄せした番号
def pad_num(s, w)
  s.rjust(w, "0")
end

# Symbol の名前の先頭を大文字に
def label(sym)
  sym.name.capitalize
end

p clean("  hello world \r\n")
p clean("\t# comment")
p pad_num("42", 5)
p pad_num("12345", 3)
p label(:user_name)
