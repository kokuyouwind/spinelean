# spinel-refuses: Range#reverse_each と、Enumerator の with_index に続く呼び出しを Spinel が断る
# 段階123: ArithmeticSequence でない Enumerator の size のうち、Spinel がコンパイルを断る形を含むもの
# （docs/decisions/2026-12-07-enumerator-size.md）。size は呼んだ時点の受け手で数える
a = [1, 2, 3]
p a.each.with_index(1).size, a.map.with_index.size
e = a.map
a.push(4)
p e.size
a.pop
a.pop
p e.size
p (1..).each.size, (1..).each_slice(2).size, (1..).each_cons(2).size, (1..).map.with_index.size
p (1..5).reverse_each.size, (5..1).reverse_each.size, (..5).reverse_each.size, (1..2.5).reverse_each.size
def sz(en)
  begin
    en.size
  rescue TypeError => ex
    ex.message
  end
end
p sz((1.0..2.0).each), sz((..5).each), sz((..5).each_slice(2))
p sz((1..).reverse_each), sz((1.5..5).reverse_each), sz((1.0..2.0).reverse_each), sz((..5.5).reverse_each)
