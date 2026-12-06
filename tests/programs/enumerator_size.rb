# 段階123: ArithmeticSequence でない Enumerator の size（CRuby 4.0.4 の enumerator_size と、Enumerator を作るメソッドが渡す大きさの関数）
# docs/decisions/2026-12-07-enumerator-size.md。Spinel がコンパイルを断る形は enumerator_size_more.rb に分けた
a = [1, 2, 3]
p a.each.size, a.map.size, a.select.size, a.reject.size, a.filter_map.size, a.flat_map.size
p a.each_with_index.size, a.each_with_object([]).size, a.reverse_each.size
p a.each_slice(2).size, a.each_slice(3).size, a.each_slice(5).size
p a.each_cons(2).size, a.each_cons(3).size, a.each_cons(5).size
p [].each.size, [].each_slice(2).size, [].each_cons(2).size
p 5.times.size, 0.times.size, (-2).times.size
p 1.upto(4).size, 4.upto(1).size, 3.upto(3).size, 4.downto(1).size, 1.downto(4).size
p "abc".each_char.size, "".each_char.size
p "a".upto("e").size
p (1..5).each.size, (1...5).map.size, (5..1).each.size, (1..2.5).each.size
p ("a".."e").each.size, ("a".."e").map.size, ("a"..).each_slice(2).size, ("a".."c").each_cons(2).size
p ("a".."e").reverse_each.size
p (1..5).each_slice(2).size, (1..6).each_cons(4).size
p({ a: 1, b: 2 }.each.size, { a: 1 }.reverse_each.size, { a: 1, b: 2 }.each_slice(3).size)
p({}.each_with_index.size)
p [3, 1].chunk { |x| x.odd? }.size, [1, 2].chunk_while { |x, y| y == x + 1 }.size
p [1, 2].slice_when { |x, y| y != x + 1 }.size
p ("a".."e").step(2).size, (("a".."e") % 2).size
p 1.step(10, 3).each_with_index.size, 1.step(10, 3).each.with_index(2).size
