# クラスの定義より前に動く、値を2つ渡しうる受け手への lambda（docs/decisions/2026-12-29-block-shapes.md）
def first_of(xs) = xs.sort_by(&lambda { |x| -x })
def pick(xs) = xs.select(&->(x, y = 9) { x > 1 })

p pick([1, 2, 3])
p first_of([1, 2, 3])

class Pairs
  include Enumerable

  def each
    yield 1, 2
    yield 3, 4
  end
end

p pick([2, 0])
p Pairs.new.map { |a, b| a + b }
