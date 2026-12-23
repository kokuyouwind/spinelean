# 文字の集合の逆順の範囲の ArgumentError。両端が ASCII のときだけメッセージに範囲が出る（trnext）
def t
  yield
rescue ArgumentError => e
  e.message
end
s = "ab  c "
p t { s.count("z-a") }
p t { s.delete("F-8") }
p t { s.squeeze("^z-a") }
p t { s.tr("z-a", "x") }
p t { s.tr("a", "z-a") }
p t { s.count("a", "c-b") }
p t { s.delete("あ-a") }
p t { s.tr("あ-a", "x") }
p t { s.count("い-あ") }
p t { s.count("a-あ") }
