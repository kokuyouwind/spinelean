# case が呼ぶ private の `===` と、名前の同じ private のメソッド（docs/decisions/2026-12-30-class-body-stops.md）

class Even
  def go(o) = step(o)

  private

  def ===(o) = o.is_a?(Integer) && o.even?
  def step(o) = [:own, o]
end

e = Even.new
[1, 2, 4].each { |n| puts(case n when e then "even" else "odd" end) }
p e.go(3)
p 1.step(5, 2).to_a
begin
  e.step(1)
rescue NoMethodError => x
  puts x.message
end
