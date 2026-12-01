# 段階4（ヒープ・Array・ブロック）の目標プログラム: 配列をその場で並べ替える挿入ソート。
# 結果は整列済みで、元の要素の並べ替え。定理は lean/SpinelSem/Specs/InsertionSort.lean。
def insert(a, j)
  if j > 0
    if a[j - 1] > a[j]
      t = a[j]
      a[j] = a[j - 1]
      a[j - 1] = t
      insert(a, j - 1)
    end
  end
end

def insertion_sort(a)
  i = 1
  while i < a.size
    insert(a, i)
    i = i + 1
  end
  a
end

a = [5, 2, 9, 1, 5, 6]
b = a
insertion_sort(a)
b.each { |x| puts x }
c = [3, -1, 2, 0].map { |x| x * 10 }
insertion_sort(c).each { |x| puts x }
