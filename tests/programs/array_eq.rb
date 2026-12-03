# 段階75: Array#==（別の番地の配列どうしは要素ごとに比べる。CRuby の rb_ary_equal）と、それを使う組み込みのメソッド
# （Hash の find_index([k, v])・Array の include?・find_index・count）
S = Struct.new(:xs)

# 2つの配列が同じ要素の並びか
def same_items?(a, b)
  a == b
end

# 組 [k, v] が Hash の何番目の組か（なければ nil）
def pair_index(h, k, v)
  h.find_index([k, v])
end

puts same_items?([1, 2, 3], [1, 2, 3])
puts same_items?([1, 2, 3], [1, 2])
puts same_items?([1, 2, 3], [1, 2, 4])
a = [1, 2, 3]
puts a == a
puts a != [1, 2, 3]
puts [[1, 2], [3]] == [[1, 2], [3]]
puts [[1, 2], [3]] == [[1, 2], [4]]
puts ["x", "y"] == ["x", "y"]
puts [1, 2.0] == [1.0, 2]
puts [] == []
puts [1] == 1
puts [nil, true, :a] == [nil, true, :a]
puts [:a, :b] == [:a, :c]
puts [1, "a"] == [1, "a"]
puts [1, [2]] != [1, [3]]
puts [1..2] == [1..2]
puts [S.new(1)] == [S.new(1)]
puts S.new([1, 2]) == S.new([1, 2])
puts S.new([1, 2]) == S.new([1, 3])

h = {1 => 10, 2 => 20, 3 => 20}
p pair_index(h, 2, 20)
p pair_index(h, 3, 20)
p pair_index(h, 1, 10)
p h.find_index([1, 10])
ps = [[1, 2], [3, 4]]
p ps.include?([3, 4])
p ps.include?([1, 3])
p ps.find_index([3, 4])
p ps.count([1, 2])
