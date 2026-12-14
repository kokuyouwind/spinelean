# Comparable の残り: clamp(Range) と、ユーザーの <=> を使う Array の sort!・min(n)・max(n)・sort_by
# （docs/decisions/2026-12-14-comparable-rest.md）

class Ver
  include Comparable
  attr_reader :major, :minor

  def initialize(major, minor)
    @major = major
    @minor = minor
  end

  def <=>(other)
    c = major <=> other.major
    c == 0 ? minor <=> other.minor : c
  end

  def label
    "#{major}.#{minor}"
  end
end

# Integer・Float・String の clamp(Range)
p(12.clamp(1..5))
p(-3.clamp(0..))
p(4.clamp(..3))
p(12.clamp(1...))
p(2.5.clamp(1..2))
p(0.5.clamp(1.0..2.0))
p(3.clamp(1.5..2.5))
p(2.clamp(1.5..2.5))
p("z".clamp("a".."c"))
p("0".clamp("a"..))
p("m".clamp("a".."z"))
begin
  12.clamp(1...5)
rescue ArgumentError => e
  p(e.message)
end
begin
  1.5.clamp(1.0...2.0)
rescue ArgumentError => e
  p(e.message)
end
begin
  "b".clamp("a"..."c")
rescue ArgumentError => e
  p(e.message)
end
begin
  12.clamp(5..1)
rescue ArgumentError => e
  p(e.message)
end
begin
  "b".clamp("c".."a")
rescue ArgumentError => e
  p(e.message)
end

vs = [Ver.new(1, 2), Ver.new(0, 9), Ver.new(1, 0), Ver.new(2, 1)]

# min(n)・max(n)
p(vs.min(2).map { |v| v.label })
p(vs.max(3).map { |v| v.label })
p(vs.min(0))
p(vs.max(10).map { |v| v.label })
begin
  vs.min(-1)
rescue ArgumentError => e
  p(e.message)
end

# sort_by のキーがユーザーのクラスのオブジェクト
words = ["c", "a", "d", "b"]
p(words.sort_by { |w| vs[words.index(w)] })
p(vs.sort_by { |v| Ver.new(v.minor, v.major) }.map { |v| v.label })
p([vs[0]].sort_by { |v| v }.map { |v| v.label })

# sort! は受け手を並べ替えて受け手を返す（返した配列に足すと受け手も増える）
ws = vs.dup
r = ws.sort!
r << Ver.new(9, 9)
p(ws.size)
p(ws.map { |v| v.label })
p(vs.map { |v| v.label })
us = vs.dup
us.sort_by! { |v| Ver.new(-v.major, v.minor) }
p(us.map { |v| v.label })
