# each_with_index は値を2つ渡す。もとが Enumerator のときは、渡す値の数が文面から決まらないので、lambda なら対象外で止まる
# （docs/decisions/2026-12-24-instance-exec-fixes.md）
f = [lambda { |x, y| [x, y] }, nil][0]
p [5, 6].each_with_index.each.map(&f)
