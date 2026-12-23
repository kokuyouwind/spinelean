# Hash#transform_values! はキーを探し直さず、いまの組の値を置き換える（docs/decisions/2026-12-23-cruby-mismatches.md）
k = [1]
h = { k => 1, 2 => 3 }
h.transform_values! do |v|
  k << 9
  v + 10
end
p h
p h.values
p h[2]
# each の途中でも、キーを足さないので RuntimeError にならない
k = [1]
g = { k => 1 }
g.each { g.transform_values! { |v| k << 2; v + 10 } }
p g.values
# まだ渡していない組をブロックが消したら飛ばす
d = { 1 => 1, 2 => 2, 3 => 3 }
d.transform_values! { |v| d.delete(2); v + 100 }
p d
# ブロックがキーを足すと RuntimeError
begin
  d.transform_values! { |v| d[v] = 0; v }
rescue RuntimeError => e
  puts e.message
end
p d
p({ "a" => 1.5, b: nil, nil => 2, 1.5 => 3 }.transform_values! { |v| v.to_s })
b = { 1 => 2, 3 => 4 }
x = b.transform_values! { |v| break v }
p x
