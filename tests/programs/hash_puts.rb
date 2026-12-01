# 段階20: Hash の puts・式展開・to_s（CRuby 3.4 からの `{k => v}` の形）。docs/decisions/2026-12-01-each-with-index.md
h = {1 => 2, 3 => 4}
puts h
puts({})
puts h, 5
g = {"a" => 1, "b\"c" => nil, "x\ny" => true, "t\te" => false, "#{1}" => "s"}
puts g
k = {1 => 1.5, 2 => "q\\r", 3 => "\e\a\b\f\v\r", 4 => "\x01\x7f\x00\x1f", 5 => '#$y #@z #{ #a # $', 6 => (1..3), 7 => (2...4)}
puts k
puts({1 => 1e20, 2 => -0.0, 3 => 0.1 + 0.2, 4 => -7})
m = Hash.new(0)
m["z"] += 3
m[-1] = "w"
puts m
puts "h=#{h}!"
puts h.to_s.length
s = h.to_s + "?"
puts s
# 書き換えた後の中身を出す
h[1] = 9
h.delete(3)
h[5] = 6
puts h
