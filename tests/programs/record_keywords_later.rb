# クラスの値にキーワードで `new` するとき、後で作る Struct はまだない（docs/decisions/2027-01-01-object-show-order-keys.md）
R = Data.define(:w, :h)
def mk(k) = k.new(w: 1, h: 2)
k = R
p mk(R), k.new(w: 3, h: 4)
P2 = Struct.new(:w, :h)
p mk(P2), mk(R)
k = P2
p k.new(w: 5, h: 6)
