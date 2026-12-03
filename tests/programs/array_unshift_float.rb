# 段階79: Array#unshift・prepend・insert（rb_ary_unshift_m・rb_ary_insert）と、Float を含む uniq・-・delete・Hash のキー

# 先頭に足す（配列そのものを返す）
def push_front(xs, v)
  xs.unshift(v)
end

# 位置 i の前に v を入れる（配列そのものを返す）
def insert_at(xs, i, v)
  xs.insert(i, v)
end

# 小さい順に並んだ配列に、並びを崩さないように v を入れる
def insert_sorted(xs, v)
  i = 0
  while i < xs.length && xs[i] < v
    i += 1
  end
  xs.insert(i, v)
end

# Float の重複を取り除く
def dedup_f(xs)
  xs.uniq
end

# ys にある Float を取り除いた新しい配列
def drop_f(xs, ys)
  xs - ys
end

# v に == で等しい要素を取り除く
def remove_f(xs, v)
  xs.delete(v)
end

a = [1, 2, 3]
p push_front(a, 0)
p a
a.unshift(7, 8)
p a
a.unshift
p a
p a.prepend(-1).length
b = [1, 2, 3]
p insert_at(b, 1, 9)
p insert_at(b, -2, 5)
p insert_at(b, -1, 6)
p insert_at(b, 8, 4)
b.insert(2)
p b
b.insert(0, 10, 11)
p b
begin
  insert_at([1, 2], -4, 0)
rescue IndexError => e
  puts e.message
end
c = [1, 3, 5, 7]
p insert_sorted(c, 4)
p insert_sorted(c, 0)
p insert_sorted(c, 9)
p insert_sorted([], 2)
f = [1.5, 2.0, 1.5, 0.25, 2.0]
p dedup_f(f)
p drop_f(f, [2.0, 3.0])
p drop_f([1.0, 2.0], [1])
p [1, 2.0, 3] - [3.0, 2.0]
p remove_f(f, 1.5)
p f
p [1, 1.0, 2].delete(1)
p remove_f([1.0, 2.0], 3.5)
p [1, 1.0, 2.5, 2.5].uniq
p [0.1 + 0.2, 0.3, 0.30000000000000004].uniq
h = {}
h[1.5] = 1
h[2.0] = 2
h[1.5] = h[1.5] + 10
h[1] = 3
p h
p h[2.0]
p h.key?(1.0)
p [1.5, 2.5, 1.5].tally
p [1.25, 2.5, 3.75].group_by { |x| x > 2.0 }
p [1, 2, 3, 4].group_by { |x| x / 2.0 }
p [1.5, 2.5, 3.5].uniq { |x| x.floor }
p [1, 2, 3].uniq { |x| x * 0.5 }
