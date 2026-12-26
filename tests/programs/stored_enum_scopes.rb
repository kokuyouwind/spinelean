# 別の def の同じ名前の変数や、`&` で渡す `each` で、ブロックなしのメソッドの Enumerator が読めなくならないこと
# （docs/decisions/2026-12-27-stored-enum-reads.md）
a = [1, 2, 3, 4, 5]
en = a.find
p en.class
p a.find(&:even?)

def among(xs, &b) = xs.find(&b)
def small(&b) = [1, 2, 3].find(&b)
p among(a) { |x| x > 3 }
big = ->(x) { x > 1 }
p small(&big)
p(small { |x| x < 3 })

r = ("aa".."ad")
p((r % 2).to_a)
p r.each_cons(2).each_with_index.size

def rest(r, n) = r % n
p rest(17, 5)
