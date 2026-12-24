# Enumerable のクラスの grep は、並べることと自作の `===` を要素ごとに交互に行う（docs/decisions/2026-12-24-array-pack.md）
# spinel-bug: reports/2026-12-24-grep-order-own-each.md
# Spinel は、全部並べてから `===` を呼ぶ

class P
  def ===(x)
    puts "cmp #{x}"
    true
  end
end
class E
  include Enumerable
  def each
    puts "e1"
    yield 1
    puts "e2"
    yield 2
  end
end
p E.new.grep(P.new)
p E.new.grep_v(P.new)
