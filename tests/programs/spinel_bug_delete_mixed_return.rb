# spinel-bug: reports/2026-12-04-delete-mixed-return.md
# Array#delete(x) は、== で等しかった要素のうち最後のものを返す（CRuby の rb_ary_delete）。
# Integer と Float が混ざった配列を引数で受けたメソッドを、別の呼び出しで Float の配列にも使うと、
# Spinel は混ざった配列の呼び出しで要素ではなく引数を返す（呼び出しが1つだけなら正しい）。
def remove(xs, v)
  xs.delete(v)
end
p remove([1, 1.0, 2], 1)
p remove([2.0], 2)
p [1, 1.0, 2].delete(1)
