# Enumerable のメソッドが、値を2つ渡す Enumerator（each_with_index・each_with_object）の値をブロックにどう渡すか
# （docs/decisions/2026-12-08-enumerator-values.md）。map・count・all? などは2つのまま渡し（{ |x| } の x は要素）、
# select・find・partition などは [要素, 添字] の配列1つにまとめて渡す。uniq と to_h は Spinel が違うので spinel_bug_ewi_uniq.rb・spinel_bug_ewi_to_h.rb
e = [5, 6].each_with_index
p(e.map { |x| x })
p(e.collect { |x| x })
p(e.flat_map { |x| [x] })
p(e.filter_map { |x| x })
p(e.count { |x| x == 5 })
p(e.all? { |x| x.is_a?(Integer) })
p(e.any? { |x| x == [5, 0] })
p(e.none? { |x| x == 6 })
p(e.take_while { |x| x < 6 })
p(e.find_index { |x| x == 6 })
p(e.select { |x| x == [5, 0] })
p(e.reject { |x| x == [5, 0] })
p(e.find { |x| x == [6, 1] })
p(e.partition { |x| x == [5, 0] })
p(e.sort_by { |x| -x[0] })
p(e.group_by { |x| x[1] })
p(e.map { |x, i| x + i })
p(e.count { |x, i| i == 1 })
w = [5, 6].each_with_object([])
p(w.map { |x| x })
