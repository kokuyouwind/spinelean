# spinel-bug: reports/2027-01-01-range-each-cons-size.md
# each を置き換えた Range の、大きさより長い each_cons（docs/decisions/2026-12-31-class-value-send.md）
class Range
  def each
    yield 9
    yield 8
    yield 7
  end
end

(1..2).each_cons(2) { |w| p w }
(1..2).each_cons(3) { |w| p w }
(1..1).each_cons(2) { |w| p w }
(2..1).each_cons(1) { |w| p w }
p (1..2).each_cons(3).none? { |w| w[0] > 0 }
p (1..3).each_cons(3).to_a
