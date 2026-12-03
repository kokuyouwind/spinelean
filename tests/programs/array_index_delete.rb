# 段階77: Array#index（find_index と同じ rb_ary_index）・Array#delete（rb_ary_delete）・Array#uniq（rb_ary_uniq）・Array#-（rb_ary_diff）

# v が何番目にあるか（なければ nil）
def pos(xs, v)
  xs.index(v)
end

# t より大きい最初の要素の添字
def first_above(xs, t)
  xs.index { |x| x > t }
end

# v をすべて取り除き、取り除いた要素（なければ nil）を返す
def remove(xs, v)
  xs.delete(v)
end

# 重なりを除いた新しい配列
def dedup(xs)
  xs.uniq
end

# b にない a の要素の新しい配列
def without(a, b)
  a - b
end

a = [3, 1, 4, 1, 5, 9, 2, 6]
p pos(a, 1)
p pos(a, 7)
p first_above(a, 4)
p first_above(a, 10)
p a.index("1")
b = [1, 2, 1, 3, 1]
p remove(b, 1)
p b
p remove(b, 7)
p b
s = ["a", "b", "a"]
p s.delete("a")
p s
p [:a, :b].delete(:b)
p [[1, 2], [3], [1, 2]].delete([1, 2])
c = [5, 6, 7]
p c.delete(9) { |x| x * 2 }
p c.delete(6) { |x| x * 2 }
p c
p dedup(a)
p dedup(s)
p dedup([])
p dedup([nil])
p a.uniq { |x| x % 3 }
p [7].uniq { |x| x }
p without([3, 1, 4, 1, 5], [1, 5])
p without(["x", "y", "x"], ["x"])
p without([1, 2], [])
p without([], [1])
p [nil, 1, :a, true] - [nil, :a]
p [1, "1", :one] - ["1", :one]
