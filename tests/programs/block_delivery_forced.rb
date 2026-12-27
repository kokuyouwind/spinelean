# spinel-bug: reports/2026-12-28-lambda-forced-block.md
# 値を2つ渡す each を配列にまとめて受け取る select などは、lambda もただの proc のように呼ぶ
p [5, 6].each_with_index.select(&->(x, y = 9) { p [x, y] })
p [[1, 2]].to_h(&->(x, y = 9) { [x, y] })
p({a: 1}.find(&lambda { 7 }))

def first_pair
  [5, 6].each_with_index.select(&lambda { |x| return x })
  :after
end
p first_pair

class Pairs
  include Enumerable
  def each
    yield 1, 2
    yield 3, 4
  end
end
p Pairs.new.min_by(1, &->() { 5 })
p Pairs.new.group_by(&->(a, b) { a + b })
