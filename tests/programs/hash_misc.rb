# 段階17: Hash リテラルの評価順、値に配列、メソッドに渡す・返す、each の next と return、int64 の端のキー
def mk(x)
  puts x
  x
end
h = {mk(1) => mk(2), mk(3) => mk(4)}
puts h.size
a = {"x" => [1, 2]}
a["x"].push(3)
puts a["x"].size
def count_words(ws)
  c = Hash.new(0)
  ws.each { |w| c[w] += 1 }
  c
end
r = count_words(["a", "b", "a"])
puts r["a"]
puts r["b"]
puts r["z"]
puts r.keys.size
h2 = h
puts h2 == h
n = 0
h.each do |k, v|
  next if k == 1
  n += v
end
puts n
puts h.each { |k, v| }.size
def find_key(h, t)
  h.each { |k, v| return k if v == t }
  -1
end
puts find_key({5 => 6, 7 => 8}, 8)
puts find_key({5 => 6}, 9)
big = {9223372036854775807 => 1}
puts big[9223372036854775807]
