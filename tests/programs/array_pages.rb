# 配列のブロックなしのメソッドの続き（ary[i, n]・|・*・difference・flatten・transpose・product・fetch など）。
# docs/decisions/2026-12-12-array-methods.md

# 1ページ k 件のときの pg ページ目（0 から数える）
def page(items, pg, k)
  items[pg * k, k]
end

# 2つの一覧を、重なりを除いてまとめる
def merge_lists(a, b)
  a | b
end

# 長さ n の区切りの線
def ruler(n)
  ["-"] * n
end

items = [3, 1, 4, 1, 5, 9, 2, 6]
p page(items, 0, 3)
p page(items, 2, 3)
p page(items, 3, 3)
p merge_lists([1, 2, 3], [2, 5])
p ruler(3).join
p items.difference([1, 9]).uniq
p [[1, 2], [3, 4], [5, 6]].transpose
p [1, 2].product([3, 4]).flatten
p items.fetch(-1), items.values_at(0, 2, 20)
q = items.drop(0)
p q.slice!(1, 3), q
p q.delete_at(0), q.compact!, q.sort!, q.uniq!
p items.rindex(1), items.at(-2), items.drop(5)
