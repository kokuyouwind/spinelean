# Hash をキーにする Hash（docs/decisions/2026-12-23-set-hash-rest.md）。キーは中身で比べ、組の順によらない
h = {a: 1}
p h.store({c: 3}, {a: 5})
p h, h[{c: 3}], h.key?({c: 3}), h.key?({c: 4}), h.fetch({d: 1}, 0)
k = {x: 1, y: [2, {z: nil}]}
h[k] = 7
p h[{y: [2, {z: nil}], x: 1}], h[{x: 1, y: [2, {z: 1}]}], h[{x: 1.0, y: [2, {z: nil}]}]
h[{y: [2, {z: nil}], x: 1}] = 8
p h, h.size
begin
  h.fetch({q: 1})
rescue KeyError => e
  puts e.message
end
# キーにした後で書き換えると、もとの中身でも新しい中身でも見つからない
# （組が8個までの CRuby の Hash は hash の下位1バイトしか比べないので、先に9個に増やす。docs/decisions/2026-12-20-array-keys.md）
9.times { |i| h[i] = 0 }
k[:w] = 3
p h[k], h[{x: 1, y: [2, {z: nil}]}], h.size
p h.delete({c: 3}), h.delete({c: 3}), h
# リテラル・merge・==・uniq・tally・group_by・集合の演算・Set の要素
s = +"k"
s << "ey"
p({{a: 1} => 1, {b: 1, c: 2} => 2, {c: 2, b: 1} => 3, s => 4, [1] => 5, Set[1] => 6})
p({{a: 1} => 1}.merge({{a: 1} => 2, {} => 3}), {{a: 1} => 1} == {{a: 1} => 1}, {{a: 1} => 1}.eql?({{a: 2} => 1}))
xs = [{a: 1, b: 2}, {b: 2, a: 1}, {a: 2}, [{a: 2}]]
p xs.uniq, xs.tally, xs.group_by { |x| x }, xs - [{a: 2}], xs & [[{a: 2}]], xs | [{}], xs.to_set
p Set[{a: 1}].include?({a: 1}), Set[{a: 1}] == Set[{a: 1}], {{a: 1} => 1}.rehash
class Cell
  attr_accessor :v
end
c = Cell.new
g = {}
g.store(c, 1)
g.store(Set[1, 2], 2)
p g[c], g[Set[2, 1]], g[Cell.new], {c => 3}[c]
