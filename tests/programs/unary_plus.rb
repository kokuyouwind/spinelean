# 単項の +（`+x`。Integer・Float・String の +@）と ~（`~n`。Integer#~）（docs/decisions/2026-12-07-unary-plus.md）。
# `+"..."` は frozen_string_literal のもとで書き換えられる文字列を作る書き方で、Spinel のテストに多い。
# 仕様の証明は lean/SpinelSem/Specs/UnaryPlus.lean
def mag(x)
  x < 0 ? -x : +x
end

def flip(n)
  ~n
end

def tag(s)
  +"<" + s + ">"
end

buf = +""
buf = buf + "ab"
puts buf
puts(+"lit")
puts(+"n=#{mag(-3)}")
p mag(-7)
p mag(7)
p(+2.5)
p(+-1.5)
p flip(0)
p flip(5)
p flip(-6)
p flip(flip(42))
p(~-1)
puts tag("x")
p(+(1 + 2))
