# 段階78: Array#shift（rb_ary_shift・rb_ary_shift_m）、ブロックつきの uniq・delete、nil・true・false の Hash のキー

# 先頭の要素を取り除いて返す（空なら nil）
def pop_front(xs)
  xs.shift
end

# 先頭の n 個を新しい配列にして取り除く
def take_front(xs, n)
  xs.shift(n)
end

# 前から順に取り出して足す（取り出し終えると配列は空になる）
def drain_sum(xs)
  s = 0
  while !xs.empty?
    s += xs.shift
  end
  s
end

# 3 で割った余りが同じものは、はじめのものだけ残す
def dedup_mod3(xs)
  xs.uniq { |x| x % 3 }
end

# v を取り除く（なければ -1 を返す）
def remove_or(xs, v)
  xs.delete(v) { |x| -1 }
end

a = [3, 1, 4, 1, 5]
p pop_front(a)
p a
e = []
p pop_front(e)
p e
b = [1, 2, 3, 4]
p take_front(b, 2)
p b
p take_front(b, 5)
p b
p take_front(b, 0)
begin
  take_front([1], -1)
rescue ArgumentError => ex
  p ex.message
end
q = [5, 6, 7]
p drain_sum(q)
p q
p drain_sum([])
p dedup_mod3([3, 1, 4, 1, 5, 9, 2, 6])
p dedup_mod3([7])
p dedup_mod3([])
c = [5, 6, 7, 6]
p remove_or(c, 6)
p c
p remove_or(c, 9)
p c
h = {nil => 1, true => 2, false => 3}
p h[nil]
p h[true]
p h[false]
p h.key?(nil)
h[nil] = 5
p h
p [nil, true, false, nil, 1].tally
p [1, nil, 2, nil, true, false, true].uniq
p [1, 2, 3, 4].group_by { |x| x.even? }
p [1, 2, 3, 4, 5].uniq { |x| x > 2 }
