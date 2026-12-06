# 段階109: each の中の next が StopIteration を起こして each を抜ける形と、
# Enumerator 自身を書き換えるブロックを渡す map（docs/decisions/2026-12-06-enum-stop-iter.md）

# 先に1つ next して、each の要素とその次の要素の差を集める。最後の要素で next が StopIteration を起こし、
# each を抜けて rescue に来る
def pair_diffs(xs)
  e = xs.each
  r = []
  begin
    e.next
    e.each { |x| r << e.next - x }
  rescue StopIteration
  end
  r
end

# map の中で next を呼ぶ: map の要素と、同じ位置の next の値は同じ
def twice_map(xs)
  e = xs.each
  e.map { |x| x + e.next }
end

p pair_diffs([1, 4, 9, 16, 25])
p pair_diffs([7])
p pair_diffs([])
p twice_map([1, 2, 3])
p twice_map([])
