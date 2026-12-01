# 段階4（ヒープ・Array・ブロック）の目標プログラム: 整列済みの配列の二分探索。
# 見つかれば x の位置（最初のもの）、なければ -1 を返す。定理は lean/SpinelSem/Specs/BinarySearch.lean。
def bsearch(a, x)
  lo = 0
  hi = a.size
  while lo < hi
    mid = (lo + hi) / 2
    if a[mid] < x
      lo = mid + 1
    else
      hi = mid
    end
  end
  if lo < a.size
    if a[lo] == x
      lo
    else
      -1
    end
  else
    -1
  end
end

a = [1, 3, 5, 7, 7, 9, 11]
puts bsearch(a, 7)
puts bsearch(a, 1)
puts bsearch(a, 11)
puts bsearch(a, 4)
puts bsearch(a, 12)
puts bsearch(a, 0)
