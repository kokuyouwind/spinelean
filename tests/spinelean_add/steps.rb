# bin/spinelean add --by-spec の確認用（harness/spinelean_add_check.rb）。トップレベルに代入があるので、
# トップレベルの文ごとの仕様（Step<i>・Call<i>）と、それから全体の出力を示す定理と、手で書く部分のひな形ができる（段階28）。
# ひな形を埋めた例は tests/spinelean_add/SpineleanSteps.hand.lean

def twice(s)
  s + s
end

def big(n)
  n * 4
end

xs = [1, 2, 3]
puts xs.sum
y = big(5)
puts twice("ab")
puts big(2) + y
