# bin/spinelean add --by-spec の確認用（harness/spinelean_add_check.rb）。トップレベルが def と puts f(リテラル) だけなので、
# 呼び出しの仕様（CallSpecs）と、それから全体の出力を示す定理と、手で書く部分のひな形ができる（段階27）。
# ひな形を埋めた例は tests/spinelean_add/SpineleanCalls.hand.lean

def twice(s)
  s + s
end

def big(n)
  n * 4
end

puts twice("ab")
puts big(5)
