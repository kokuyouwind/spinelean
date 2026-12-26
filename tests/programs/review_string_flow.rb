# 引数に入れ直した文字列と、配列でない値の多重代入（docs/decisions/2026-12-25-string-receivers.md）
def grown(s)
  s = +"a"
  t = +s
  t << "!"
  p s, t
end
grown("x")

n = 1
a, b = "a#{n}"
a.upcase!
p a, b
