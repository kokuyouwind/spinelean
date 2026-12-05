# 段階108: Enumerator 自身を書き換えるブロックと、長さより大きい first(n)（docs/decisions/2026-12-06-enum-self-next.md）
# next は Enumerator の位置を進める（Enumerator 自身を書き換える）が、each は next の位置と関係なく最初から回る
# （CRuby は next を別の Fiber で回す）

# each の中で next を呼ぶ: 先に1つ next して、each の要素とその次の要素の差を集める
def diffs(xs)
  e = xs.each
  r = []
  n = xs.length - 1
  e.next if n > 0
  i = 0
  e.each do |x|
    r << e.next - x if i < n
    i += 1
  end
  r
end

# each の中で next を呼ぶ: each の要素と、同じ位置の next の値は同じ
def twice_each(xs)
  e = xs.each
  r = []
  e.each { |x| r << x + e.next }
  r
end

# 長さより大きい first(n) は、全部の要素を並べた新しい配列
def first_upto(xs, n)
  xs.each.first(n)
end

p diffs([1, 4, 9, 16, 25])
p diffs([7])
p diffs([])
p twice_each([1, 2, 3])
p twice_each([])
p first_upto([4, 5], 5)
p first_upto([4, 5, 6], 2)
p first_upto([], 3)
p (1..3).each.first(10)
p 1.step(10, 4).first(7)
