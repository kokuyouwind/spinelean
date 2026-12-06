# 段階116: with_index の Enumerator を、ブロックの中で同じ Enumerator の next を呼びながら回す
# （docs/decisions/2026-12-06-wi-self-next.md）
# next は Enumerator の位置を進める（Enumerator 自身を書き換える）が、map・each は next の位置と関係なく最初から回る
# （CRuby は next を別の Fiber で回す）

# map の中で next を呼ぶ: i 回目の next は i 番目の組 [x, o + i] を返す
def scaled_next(xs, o)
  e = xs.each.with_index(o)
  e.map { |x, i| x * e.next[1] }
end

# select の中で next を呼ぶ: next の添字と each の添字は同じ
def same_index(xs)
  e = xs.each.with_index(1)
  e.select { |x, i| e.next[1] == i }
end

# 先に1つ next してから、each の中で次の組との差を集める（最後は StopIteration で抜ける）
def next_gaps(xs)
  e = xs.each.with_index(1)
  r = []
  begin
    e.next
    e.each { |x, i| r << (e.next[0] - x) * i }
  rescue StopIteration
    r << 0
  end
  r
end

p scaled_next([3, 4, 5], 1)
p scaled_next([2, 7], 10)
p scaled_next([], 0)
p same_index([5, 6, 7])
p next_gaps([1, 4, 9, 16])
p next_gaps([8])
p next_gaps([])
