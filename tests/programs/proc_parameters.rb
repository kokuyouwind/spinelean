# ブロック・proc・lambda の、必須でない引数・`*r`・後ろの必須の引数・分解・`&b`（harness/source_rewrite_procs.rb が読む前に書き換える。
# docs/decisions/2026-12-24-proc-parameters.md）

# ブロックの引数。渡した値が1つの配列なら、分けて受け取る
[[1, 2], [3], []].each { |a, b = a.to_s| p [a, b] }
[[1, 2, 3, 4], [5]].each { |a, *r, z| p [a, r, z] }
[[1, [2, 3]], [4, [5]]].each { |a, (b, c)| p [a, b, c] }
[[1, 2], 3].each { |a = 9| p a }
[[1, 2], 3].each { |*r| p r }
[[1, 2], 3].each { |a,| p a }
p([5, 6].each_with_index.map { |x, i = 0, *r| [x, i, r] })
p({ a: 1, b: 2 }.map { |k, v = 7, w = 8| [k, v, w] })
p([[1, 2], [3, 4]].each_with_object([]) { |(a, b), memo| memo << a + b })

# yield で渡す値の数がまちまちなとき
def each_kind
  yield
  yield 1
  yield 1, 2
  yield [3, 4, 5]
end
each_kind { |a, b = :none, *r| p [a, b, r] }
each_kind { |*r, z| p [r, z] }

# proc は足りない引数を nil にし、lambda は ArgumentError を起こす
area = proc { |w, h = w| w * h }
p area.call(3), area.call(3, 4), area.call([5, 6]), area.(2), area[7]
add = lambda { |a, b = 10, *r| [a, b, r] }
p add.call(1), add.call(1, 2), add.call(1, 2, 3)
begin
  add.call
rescue ArgumentError => e
  puts e.message
end
pair = ->(a, (b, c), d = a) { [a, b, c, d] }
p pair.call(1, [2, 3]), pair.call(1, 2, 3)
p add.arity, area.arity, add.lambda?, area.lambda?

# 既定値は呼ぶたびに、前の引数を使って左から決まる
count = 0
tick = ->(a = (count += 1), b = a * 2) { [a, b] }
p tick.call, tick.call(10), tick.call, count

# メソッドが返す lambda、&b で受けたブロック、メソッドに渡す proc
def scaler(k) = ->(x, y = k) { x * y }
p scaler(3).call(5), scaler(3).call(5, 2)
def twice(&b)
  [b.call(1), b.call(1, 2)]
end
p twice { |a, b = 0| a - b }
p [[1, 2], [3, 4]].map(&area)
def with_block(&b) = b
run = ->(x, &b) { b ? b.call(x) : x }
p run.call(4) { |x| x + 1 }, run.call(4)

# ブロックの中だけの変数と、`it`
y = 5
[1, 2].each { |x; y| y = x }
p y
p [1, 2].map { it * 2 }
