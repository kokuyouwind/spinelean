# 凍結した Array（docs/decisions/2026-12-22-freeze.md）。書き換えるメソッドは、何も変わらないときも FrozenError
A = [3, 1, 2].freeze
B = %w[x y].freeze
p A.frozen?, A, A.sort, A.max, A + [1], [0] + A, A == [3, 1, 2], [3, 1, 2] == A, A.include?(1), A.first, A[1], A.sum
def t; yield; rescue FrozenError => e; puts "#{e.class}: #{e.message}"; end
t { A << 1 }
t { A.push }
t { A.map! { |x| puts "no"; x } }
t { A.sort_by! { |x| puts "no"; x } }
t { A.uniq! }
t { A.pop }
t { A.clear }
t { A.delete(1) }
t { p A.delete(100) }
t { A.delete_at(0) }
t { p A.delete_at(100) }
t { A[0] = 1 }
t { A.concat(B) }
t { A.fill(0) }
t { A.fill { |i| puts "no"; i } }
t { A.keep_if { |i| puts "no"; true } }
x = A.map { |v| v * 2 }
x << 1
p x.frozen?, x, A.dup.frozen?, A.select { |v| v > 1 }, A.each_with_index.to_a, A.each_slice(2).to_a
a, b = A
p a, b
B.each { |s| puts s }
puts A, B.join(",")
puts "#{A}"
x = [[1, 2].freeze, [3]].freeze
x[1] << 4
p x, x.flatten, x[0].frozen?, x[1].frozen?
x.each { |q, r| p q, r }
t { x[0] << 1 }
h = { A => 1 }
p h[[3, 1, 2]], h
y = [1]
z = y.freeze
t { y << 2 }
y += [2]
y << 3
p y
p [A, B].flatten, A.zip(B), [1].concat(A), A <=> [3], A.eql?([3, 1, 2]), [9].replace(A), A.first(2), A.reverse, A * 2, A - [1]
p 1.frozen?, :a.frozen?, nil.frozen?, (1..2).frozen?, 1.5.frozen?
