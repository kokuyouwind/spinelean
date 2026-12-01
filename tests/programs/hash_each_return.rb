# 段階17: each の中の return で抜けた後も、each の数が戻ってキーを足せる
def f(h)
  h.each { |k, v| return k }
  0
end
h = {1 => 2}
puts f(h)
h[3] = 4
puts h.size
