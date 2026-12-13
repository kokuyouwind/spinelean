# dump で書いたメソッドと、その仕様（docs/decisions/2026-12-13-string-misc.md）

# 文字列を Ruby のリテラルとして書いた形
def literal(s)
  s.dump
end

p literal("hello world")
p literal("a\tb\"c")
p literal("1 \#{x}")
