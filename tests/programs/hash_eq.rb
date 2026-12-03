# 段階76: Hash#==（別の番地の Hash どうしは組ごとに比べる。CRuby の rb_hash_equal。既定値は比べない）と、それを使う組み込みのメソッド
S = Struct.new(:h)

# 2つの Hash が同じ組を持つか（並び順は問わない）
def same_map?(a, b)
  a == b
end

puts same_map?({1 => 2, 3 => 4}, {3 => 4, 1 => 2})
puts same_map?({1 => 2, 3 => 4}, {1 => 2})
puts same_map?({1 => 2, 3 => 4}, {1 => 2, 3 => 5})
puts same_map?({1 => 2}, {2 => 1})
puts same_map?({}, {})
h = {"a" => 1}
puts h == h
puts h != {"a" => 1}
puts({:a => [1, 2], :b => [3]} == {:b => [3], :a => [1, 2]})
puts({:a => [1, 2]} == {:a => [1, 3]})
puts({1 => {2 => 3}} == {1 => {2 => 3}})
puts({1 => nil} == {2 => nil})
puts({1 => 2.0} == {1 => 2})
d = Hash.new(5)
puts d == {}
puts [{1 => 2}, {3 => 4}] == [{1 => 2}, {3 => 4}]
puts S.new({1 => 2}) == S.new({1 => 2})
puts({1 => 2} == [[1, 2]])
hs = [{1 => 2}, {3 => 4}]
p hs.include?({3 => 4})
p hs.include?({3 => 5})
p hs.count({1 => 2})
p hs.find_index({3 => 4})
